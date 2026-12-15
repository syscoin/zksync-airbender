import Init

set_option autoImplicit false
set_option maxRecDepth 2048

/-! NC4 sparse codec, airbender 06ce4450. Pure value-level model.
No allocation failures, outer magic, verifier or statement binding are modeled. -/

namespace NC4.Sparse
abbrev Word := BitVec 32
abbrev Byte := BitVec 8
def maxWords : Nat := 524288

def bits (n : Nat) (w : Word) := List.ofFn (fun i : Fin n => w.getLsbD i.val)
def bitmap (bs : List Bool) : Word := (BitVec.ofBoolListLE bs).setWidth 32

@[simp] theorem bits_length (w : Word) (n : Nat) : (bits n w).length = n := List.length_ofFn

theorem bitmap_bit (bs : List Bool) {i : Nat} (hi : i < 32) :
    (bitmap bs).getLsbD i = bs[i]?.getD false := by
  simp [bitmap, hi, List.getD_eq_getElem?_getD]

theorem bits_bitmap {bs : List Bool} {n : Nat} (size : bs.length = n) (small : n ≤ 32) :
    bits n (bitmap bs) = bs := by
  apply List.ext_getElem (by simp [size])
  intro i _ hb
  have hi : i < 32 := by omega
  simp only [bits, List.getElem_ofFn, bitmap_bit bs hi, List.getElem?_eq_getElem hb]
  rfl

theorem bitmap_bits (w : Word) : bitmap (bits 32 w) = w := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [bitmap_bit _ hi, List.getElem?_eq_getElem (by simpa using hi)]
  simp only [bits, List.getElem_ofFn, Option.getD_some]

def top (x : Word) : Bool := x.getLsbD 31
def clear (x : Word) : Word := x &&& 0x7fffffff
def inject (x : Word) (b : Bool) : Word := x ||| ((BitVec.ofBool b).setWidth 32 <<< 31)

theorem inject_bit (x : Word) (b : Bool) {i : Nat} (hi : i < 31) :
    (inject x b).getLsbD i = x.getLsbD i := by
  simp [inject, BitVec.getLsbD_shiftLeft, hi]

theorem clear_bit (x : Word) {i : Nat} (hi : i < 31) :
    (clear x).getLsbD i = x.getLsbD i := by
  have mask : (0x7fffffff : Word) = (BitVec.allOnes 31).setWidth 32 := rfl
  have hi' : i < 32 := by omega
  rw [clear, mask]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi, hi']

@[simp] theorem top_clear (x : Word) : top (clear x) = false := by
  change (x &&& (0x7fffffff : Word)).getLsbD 31 = false
  rw [BitVec.getLsbD_and]
  exact Bool.and_false _

theorem top_inject (x : Word) (b : Bool) : top (inject x b) = (top x || b) := by
  simp [top, inject]

theorem source_inject (x last : Word) (j : Nat) :
    inject x (last.getLsbD j) = x ||| ((last >>> j) <<< 31) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  by_cases h : i < 31
  · rw [inject_bit _ _ h]
    simp [BitVec.getLsbD_shiftLeft, h]
  · have eq : i = 31 := by omega
    subst i
    change top (inject x (last.getLsbD j)) = _
    rw [top_inject]
    simp [top]

theorem clear_inject {x : Word} (hx : top x = false) (b : Bool) :
    clear (inject x b) = x := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  by_cases h : i < 31
  · rw [clear_bit _ h, inject_bit _ _ h]
  · have eq : i = 31 := by omega
    subst i
    exact (top_clear _).trans hx.symm

theorem inject_clear (x : Word) : inject (clear x) (top x) = x := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  by_cases h : i < 31
  · rw [inject_bit _ _ h, clear_bit _ h]
  · have eq : i = 31 := by omega
    subst i
    exact (top_inject _ _).trans (by rw [top_clear, Bool.false_or]; rfl)

theorem bitmap_low {w : Word} (low : top w = false) : bitmap (bits 31 w) = w := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [bitmap_bit _ hi]
  by_cases h : i < 31
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp only [bits, List.getElem_ofFn, Option.getD_some]
  · have eq : i = 31 := by omega
    subst i
    rw [List.getElem?_eq_none (by simp)]
    exact low.symm

theorem cut_take {α : Type} {xs : List α} {n : Nat} (h : xs.length = n) (ys : List α) :
    (xs ++ ys).take n = xs := h ▸ List.take_left

theorem cut_drop {α : Type} {xs : List α} {n : Nat} (h : xs.length = n) (ys : List α) :
    (xs ++ ys).drop n = ys := h ▸ List.drop_left

def shrink (g : List Word) : List Word :=
  List.zipWith inject (g.take 31) (bits 31 ((g.drop 31).headD 0))

def inflate (xs : List Word) := xs.map clear ++ [bitmap (xs.map top)]

theorem shrink_parts {xs : List Word} (hx : xs.length = 31) (last : Word) :
    shrink (xs ++ [last]) = List.zipWith inject xs (bits 31 last) := by
  rw [shrink, cut_take hx, cut_drop hx]
  rfl

theorem shrink_length {g : List Word} (h : g.length = 32) : (shrink g).length = 31 := by
  simp [shrink, h]

theorem inflate_length {xs : List Word} (h : xs.length = 31) : (inflate xs).length = 32 := by
  simp [inflate, h]

theorem unzip_inject {xs : List Word} {bs : List Bool} (size : xs.length = bs.length)
    (low : ∀ x ∈ xs, top x = false) :
    (List.zipWith inject xs bs).map clear = xs ∧ (List.zipWith inject xs bs).map top = bs := by
  induction xs generalizing bs with
  | nil => cases bs <;> simp_all
  | cons x xs ih =>
    cases bs with
    | nil => simp at size
    | cons b bs =>
      have hx := low x (List.mem_cons_self ..)
      obtain ⟨a,d⟩ := ih (Nat.succ.inj size) (fun y hy => low y (List.mem_cons_of_mem _ hy))
      rw [List.zipWith_cons_cons, List.map_cons, List.map_cons, clear_inject hx, top_inject, a, d, hx]
      simp

theorem zip_extract (xs : List Word) :
    List.zipWith inject (xs.map clear) (xs.map top) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, inject_clear, ih]

theorem inflate_shrink {g : List Word} (size : g.length = 32)
    (low : ∀ x ∈ g, top x = false) : inflate (shrink g) = g := by
  obtain ⟨last,hl⟩ := List.length_eq_one_iff.mp (show (g.drop 31).length = 1 by simp [size])
  have hs : (g.take 31).length = 31 := by simp [size]
  have parts := List.take_append_drop 31 g
  rw [hl] at parts
  have good : ∀ x ∈ g.take 31 ++ [last], top x = false := by rw [parts]; exact low
  obtain ⟨a,b⟩ := unzip_inject (bs := bits 31 last) (xs := g.take 31)
    (by rw [hs, bits_length]) (fun x hx => good x (List.mem_append.mpr (.inl hx)))
  have topLast := good last (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
  rw [← parts, shrink_parts hs, inflate, a, b, bitmap_low topLast]

theorem shrink_inflate {xs : List Word} (size : xs.length = 31) :
    shrink (inflate xs) = xs := by
  rw [inflate, shrink_parts (by simpa using size : (xs.map clear).length = 31),
    bits_bitmap (by simpa using size : (xs.map top).length = 31) (by decide), zip_extract]

def nz (w : Word) : Bool := decide (w ≠ 0#32)
def occupied (xs : List Word) : Word := bitmap (xs.map nz)
def live (xs : List Word) := xs.filter nz

theorem occupied_bit (xs : List Word) {i : Nat} (hi : i < 32) :
    (occupied xs).getLsbD i = (xs[i]?.map nz).getD false := by
  rw [occupied, bitmap_bit _ hi, List.getElem?_map]

theorem popcount (xs : List Word) :
    (BitVec.ofBoolListLE (xs.map nz)).cpop.toNat = (live xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, BitVec.ofBoolListLE, BitVec.toNat_cpop_concat, ih]
    unfold live
    rw [List.filter_cons]
    cases h : nz x <;> simp [Nat.add_comm]

theorem count_occupied {g : List Word} (h : g.length = 32) :
    (occupied g).cpop.toNat = (live g).length := by
  rw [occupied, bitmap, BitVec.toNat_cpop_setWidth_eq_of_le (by simp [h]), popcount]

private theorem zeros_of_empty {xs : List Word} (h : live xs = []) :
    xs = List.replicate xs.length 0#32 := by
  unfold live nz at h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0#32
    · subst x
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at h
      rw [List.length_cons, List.replicate_succ, ← ih h]
    · simp [hx] at h

abbrev Read := Option (List Word × List Word)
def prepend (x : Word) (r : Read) : Read := r.map (fun p => (x :: p.1, p.2))

/-- Walk the bits from least to most significant, consuming only occupied words. -/
def fill : List Bool → List Word → Read
  | [], data => some ([], data)
  | false :: bs, data => prepend 0#32 (fill bs data)
  | true :: _, [] => none
  | true :: bs, x :: data =>
    if x = 0#32 then none else prepend x (fill bs data)

theorem fill_live (g rest : List Word) : fill (g.map nz) (live g ++ rest) = some (g, rest) := by
  unfold live
  induction g with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0#32
    · subst x
      have h0 : nz 0#32 = false := rfl
      rw [List.map_cons, List.filter_cons, h0, ite_eq_right (by decide), fill, ih]
      rfl
    · have ht : nz x = true := by exact decide_eq_true hx
      rw [List.map_cons, List.filter_cons, ht, ite_eq_left rfl, List.cons_append, fill, ite_eq_right hx, ih]
      rfl

theorem fill_exact {bs : List Bool} {data g rest : List Word}
    (h : fill bs data = some (g,rest)) : g.map nz = bs ∧ live g ++ rest = data := by
  induction bs generalizing data g with
  | nil =>
    simp [fill] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    cases b with
    | false =>
      cases e : fill bs data with
      | none => simp [fill, e, prepend] at h
      | some p =>
        obtain ⟨l,r⟩ := p
        simp [fill, e, prepend] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨a,d⟩ := ih e
        exact ⟨congrArg (false :: ·) a, d⟩
    | true =>
      cases data with
      | nil => simp [fill] at h
      | cons x data =>
        by_cases hx : x = 0#32
        · simp [fill,hx] at h
        cases e : fill bs data with
        | none => simp [fill, e, hx, prepend] at h
        | some p =>
          obtain ⟨l,r⟩ := p
          simp [fill, e, hx, prepend] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨a,d⟩ := ih e
          have hn : nz x = true := by exact decide_eq_true hx
          unfold live at d ⊢
          rw [List.map_cons, hn, a, List.filter_cons, hn, ite_eq_left rfl, List.cons_append, d]
          exact ⟨rfl,rfl⟩

inductive Mode where
  | dense | compact | sparse | zero
  deriving DecidableEq

def bitOr (g : List Word) : Word := g.foldr (· ||| ·) 0#32
def low (g : List Word) : Bool := !(top (bitOr g))

theorem low_iff (g : List Word) : low g = true ↔ ∀ x ∈ g, top x = false := by
  induction g with
  | nil => simp only [List.not_mem_nil, false_implies, implies_true, iff_true]; rfl
  | cons x xs ih =>
    change (!(top (x ||| bitOr xs))) = true ↔ _
    rw [List.forall_mem_cons, ← ih]
    change (!(top (x ||| bitOr xs))) = true ↔ _ ∧ (!(top (bitOr xs))) = true
    simp only [top, BitVec.getLsbD_or, Bool.not_eq_true', Bool.or_eq_false_iff]

def classify (g : List Word) : Mode :=
  let m := occupied g
  if m = 0#32 then .zero
  else if m.cpop.toNat + 1 + (low g).toNat < 32 then .sparse
  else if low g then .compact else .dense

def payload : Mode → List Word → List Word
  | .dense, g => g
  | .compact, g => shrink g
  | .sparse, g => occupied g :: live g
  | .zero, _ => []

def writeGroup (g : List Word) := payload (classify g) g

theorem payload_bound {g : List Word} (size : g.length = 32) : (writeGroup g).length ≤ 32 := by
  unfold writeGroup classify
  simp only [count_occupied size]
  split
  · exact Nat.zero_le _
  split
  · rw [payload, List.length_cons]
    omega
  split
  · rw [payload, shrink_length size]
    decide
  · rw [payload, size]; decide

def parse : Mode → List Word → Read
  | .dense, data => if 32 ≤ data.length then some (data.take 32,data.drop 32) else none
  | .compact, data => if 31 ≤ data.length then some (inflate (data.take 31),data.drop 31) else none
  | .sparse, [] => none
  | .sparse, m :: data => fill (bits 32 m) data
  | .zero, data => some (List.replicate 32 0#32, data)

def readGroup (mode : Mode) (data : List Word) : Read := do
  let (g,rest) ← parse mode data
  if classify g = mode then some (g,rest) else none

private theorem all_zeros {g : List Word} (size : g.length = 32) (h : occupied g = 0#32) :
    g = List.replicate 32 0#32 := by
  have count := (count_occupied size).symm
  rw [h] at count
  have empty : live g = [] := List.length_eq_zero_iff.mp (count.trans (by decide))
  exact (zeros_of_empty empty).trans (by rw [size])

theorem parse_write {g : List Word} (size : g.length = 32) (rest : List Word) :
    parse (classify g) (writeGroup g ++ rest) = some (g,rest) := by
  unfold writeGroup classify
  dsimp only
  split
  · rename_i h
    rw [payload, List.nil_append, parse, ← all_zeros size h]
  split
  · rw [payload, List.cons_append, parse, occupied, bits_bitmap (by simpa using size) (by decide),
      fill_live]
  split
  · rename_i h
    have small := shrink_length size
    rw [payload, parse, ite_eq_left (by simp [small]), cut_take small, cut_drop small,
      inflate_shrink size ((low_iff _).mp h)]
  · rw [payload, parse, ite_eq_left (by simp [size]), cut_take size, cut_drop size]

theorem read_write {g : List Word} (size : g.length = 32) (rest : List Word) :
    readGroup (classify g) (writeGroup g ++ rest) = some (g,rest) := by
  simp [readGroup, parse_write size]

theorem parse_exact {mode : Mode} {data g rest : List Word}
    (h : parse mode data = some (g,rest)) :
    g.length = 32 ∧ payload mode g ++ rest = data := by
  cases mode with
  | dense =>
    rw [parse] at h
    split at h
    · rename_i enough
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by simp [enough], List.take_append_drop _ _⟩
    · contradiction
  | compact =>
    rw [parse] at h
    split at h
    · rename_i enough
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have size : (data.take 31).length = 31 := by simp [enough]
      exact ⟨inflate_length size, by rw [payload, shrink_inflate size, List.take_append_drop]⟩
    · contradiction
  | sparse =>
    cases data with
    | nil => contradiction
    | cons m data =>
      rw [parse] at h
      obtain ⟨map,liveData⟩ := fill_exact h
      have size := congrArg List.length map
      exact ⟨by simpa using size, by
        rw [payload, occupied, map, bitmap_bits, List.cons_append, liveData]⟩
  | zero =>
    rw [parse] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl,rfl⟩

theorem read_exact {mode : Mode} {data g rest : List Word}
    (h : readGroup mode data = some (g,rest)) :
    g.length = 32 ∧ classify g = mode ∧ writeGroup g ++ rest = data := by
  cases e : parse mode data with
  | none => simp [readGroup,e] at h
  | some p =>
    obtain ⟨l,r⟩ := p
    simp [readGroup,e] at h
    obtain ⟨ok,rfl,rfl⟩ := h
    obtain ⟨size,body⟩ := parse_exact e
    exact ⟨size,ok,by rw [writeGroup,ok,body]⟩

/-- Unprocessed words form the uncompressed tail. -/
def writeMany : Nat → List Word → List Mode × List Word
  | 0, xs => ([],xs)
  | n+1, xs =>
    let g := xs.take 32
    let next := writeMany n (xs.drop 32)
    (classify g :: next.1, writeGroup g ++ next.2)

def readMany : List Mode → List Word → Read
  | [], data => some ([],data)
  | m :: ms, data => do
    let (g,after) ← readGroup m data
    let (other,tail) ← readMany ms after
    return (g ++ other,tail)

theorem many_roundtrip {n : Nat} {xs : List Word} (enough : 32*n ≤ xs.length) :
    (writeMany n xs).1.length = n ∧ (writeMany n xs).2.length ≤ xs.length ∧
      readMany (writeMany n xs).1 (writeMany n xs).2 =
        some (xs.take (32*n),xs.drop (32*n)) := by
  induction n generalizing xs with
  | zero => simp [writeMany, readMany]
  | succ n ih =>
    have size : (xs.take 32).length = 32 := List.length_take_of_le (by omega)
    obtain ⟨num,limit,read⟩ := ih (xs := xs.drop 32) (by rw [List.length_drop]; omega)
    rw [writeMany]
    refine ⟨congrArg Nat.succ num, ?_, ?_⟩
    · have small := payload_bound size
      rw [List.length_drop] at limit
      dsimp only
      rw [List.length_append]
      omega
    · rw [Nat.mul_succ, Nat.add_comm (32*n), List.take_add]
      simp [readMany, read_write size, read, List.drop_drop]

theorem many_exact {modes : List Mode} {data front tail : List Word}
    (h : readMany modes data = some (front,tail)) :
    front.length = 32*modes.length ∧ writeMany modes.length (front ++ tail) = (modes,data) := by
  induction modes generalizing data front with
  | nil =>
    simp [readMany] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    cases eg : readGroup m data with
    | none => simp [readMany,eg] at h
    | some p =>
      obtain ⟨g,after⟩ := p
      obtain ⟨size,mode,body⟩ := read_exact eg
      cases em : readMany ms after with
      | none => simp [readMany,eg,em] at h
      | some p =>
        obtain ⟨other,r⟩ := p
        simp [readMany,eg,em] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨len,back⟩ := ih em
        constructor
        · rw [List.length_append, size, len, List.length_cons, Nat.mul_succ, Nat.add_comm]
        · rw [List.append_assoc, List.length_cons, writeMany, cut_take size, cut_drop size, back,
            mode]
          dsimp only
          rw [body]

def body (xs : List Word) := writeMany (xs.length / 32) xs

def decodeBody (n : Nat) (modes : List Mode) (data : List Word) : Option (List Word) := do
  if modes.length ≠ n / 32 ∨ data.length > n then none else
  let (front,tail) ← readMany modes data
  if tail.length = n % 32 then some (front ++ tail) else none

theorem body_roundtrip (xs : List Word) :
    (body xs).1.length = xs.length / 32 ∧
    decodeBody xs.length (body xs).1 (body xs).2 = some xs := by
  obtain ⟨num,limit,read⟩ := many_roundtrip (xs := xs) (Nat.mul_div_le xs.length 32)
  have tail : (xs.drop (32*(xs.length/32))).length = xs.length % 32 := by
    rw [List.length_drop]
    omega
  exact ⟨num,by simp [body,decodeBody,num,Nat.not_lt.mpr limit,read,tail]⟩

theorem body_exact {n : Nat} {modes : List Mode} {data xs : List Word}
    (h : decodeBody n modes data = some xs) :
    xs.length = n ∧ body xs = (modes,data) := by
  unfold decodeBody at h
  split at h
  · contradiction
  rename_i fit
  have num : modes.length = n/32 := by omega
  cases em : readMany modes data with
  | none => simp [em] at h
  | some p =>
    obtain ⟨front,tail⟩ := p
    simp [em] at h
    obtain ⟨rem,rfl⟩ := h
    obtain ⟨len,eq⟩ := many_exact em
    have done : (front ++ tail).length = n := by rw [List.length_append]; omega
    exact ⟨done, by rw [body, done, ← num, eq]⟩

/-- Little-endian quads serve both 4×2-bit tag bytes and 4×8-bit data words. -/
def quad {n : Nat} (a b c d : BitVec n) : BitVec (n+n+n+n) := d ++ c ++ b ++ a

def fields (n : Nat) (w : BitVec (n+n+n+n)) : BitVec n × BitVec n × BitVec n × BitVec n :=
  (w.extractLsb' 0 n, w.extractLsb' n n, w.extractLsb' (n+n) n, w.extractLsb' (n+n+n) n)

theorem fields_quad {n : Nat} (a b c d : BitVec n) : fields n (quad a b c d) = (a,b,c,d) := by
  unfold fields quad
  rw [BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_eq_self,
    BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self,
    BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_eq_self,
    BitVec.extractLsb'_append_eq_of_le (by omega), Nat.add_sub_cancel,
    BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self,
    BitVec.extractLsb'_append_eq_of_add_le (by omega), BitVec.extractLsb'_eq_self,
    BitVec.extractLsb'_append_eq_of_le (by omega), Nat.add_sub_cancel,
    BitVec.extractLsb'_append_eq_of_le (by omega), Nat.add_sub_cancel,
    BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self, BitVec.extractLsb'_eq_self]

theorem quad_fields {n : Nat} (w : BitVec (n+n+n+n)) :
    quad (fields n w).1 (fields n w).2.1 (fields n w).2.2.1 (fields n w).2.2.2 = w := by
  dsimp only [quad, fields]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega),
    BitVec.extractLsb'_append_extractLsb']

def le (w : Word) : List Byte :=
  let q := fields 8 w
  [q.1,q.2.1,q.2.2.1,q.2.2.2]

theorem le_quad (a b c d : Byte) : le (quad a b c d) = [a,b,c,d] := by
  simp only [le, fields_quad]

def bytesOf (xs : List Word) : List Byte := xs.flatMap le
def wordsOf : List Byte → Option (List Word)
  | [] => some []
  | a :: b :: c :: d :: rest => (wordsOf rest).map (quad a b c d :: ·)
  | _ => none

theorem words_bytes (xs : List Word) : wordsOf (bytesOf xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change wordsOf ((le x) ++ bytesOf xs) = _
    simp only [le, List.cons_append, List.nil_append, wordsOf, quad_fields, ih]
    rfl

theorem bytes_words {bs : List Byte} {ws : List Word} (h : wordsOf bs = some ws) :
    bytesOf ws = bs := by
  induction bs using wordsOf.induct generalizing ws with
  | case1 =>
    simp [wordsOf] at h
    subst ws
    rfl
  | case2 a b c d rest ih =>
    rw [wordsOf,Option.map_eq_some_iff] at h
    obtain ⟨xs,r,rfl⟩ := h
    change le (quad a b c d) ++ bytesOf xs = _
    rw [le_quad, ih r]
    rfl
  | case3 => simp_all [wordsOf]

def code : Mode → BitVec 2
  | .dense => 0
  | .compact => 1
  | .sparse => 2
  | .zero => 3

def fromCode (x : BitVec 2) : Mode :=
  match x.toNat with
  | 0 => .dense
  | 1 => .compact
  | 2 => .sparse
  | _ => .zero

theorem from_code (m : Mode) : fromCode (code m) = m := by cases m <;> rfl

theorem code_from (x : BitVec 2) : code (fromCode x) = x := by
  have lt := x.isLt
  have h : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
    simp only [← BitVec.toNat_inj]
    change x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3
    omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

def tag (a b c d : Mode) : Byte := quad (code a) (code b) (code c) (code d)
def modes (b : Byte) : Mode × Mode × Mode × Mode :=
  let f := fields 2 b
  (fromCode f.1, fromCode f.2.1, fromCode f.2.2.1, fromCode f.2.2.2)

theorem modes_tag (a b c d : Mode) : modes (tag a b c d) = (a,b,c,d) := by
  simp only [modes, tag, fields_quad, from_code]

theorem byte_as_tag (x : Byte) : ∃ a b c d, x = tag a b c d := by
  let t := modes x
  refine ⟨t.1,t.2.1,t.2.2.1,t.2.2.2,?_⟩
  simp only [t,modes,tag,code_from,quad_fields]

def tags : List Mode → List Byte
  | [] => []
  | [a] => [tag a .dense .dense .dense]
  | [a,b] => [tag a b .dense .dense]
  | [a,b,c] => [tag a b c .dense]
  | a :: b :: c :: d :: ms => tag a b c d :: tags ms

theorem tag_count (ms : List Mode) : (tags ms).length = (ms.length + 3)/4 := by
  induction ms using tags.induct <;> simp only [tags, List.length_cons, List.length_nil] <;> omega

/-- Read the required tag bytes, checking every unused two-bit field for zero. -/
def readTags : Nat → List Byte → Option (List Mode × List Byte)
  | 0, bs => some ([],bs)
  | _+1, [] => none
  | 1, x :: rest =>
    let (a,b,c,d) := modes x
    if b = .dense ∧ c = .dense ∧ d = .dense then some ([a],rest) else none
  | 2, x :: rest =>
    let (a,b,c,d) := modes x
    if c = .dense ∧ d = .dense then some ([a,b],rest) else none
  | 3, x :: rest =>
    let (a,b,c,d) := modes x
    if d = .dense then some ([a,b,c],rest) else none
  | n+4, x :: rest => do
    let (a,b,c,d) := modes x
    let (ms,after) ← readTags n rest
    return (a :: b :: c :: d :: ms,after)

theorem read_tags (ms : List Mode) (rest : List Byte) :
    readTags ms.length (tags ms ++ rest) = some (ms,rest) := by
  induction ms using tags.induct <;> simp_all [tags, readTags, modes_tag]

theorem tags_exact {n : Nat} {bs rest : List Byte} {ms : List Mode}
    (h : readTags n bs = some (ms,rest)) : ms.length = n ∧ tags ms ++ rest = bs := by
  induction n using Nat.strongRecOn generalizing bs ms with
  | ind n ih =>
  match n,bs with
  | 0,bs =>
    simp [readTags] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | n+1,[] => simp [readTags] at h
  | 1,x::xs =>
    obtain ⟨a,b,c,d,rfl⟩ := byte_as_tag x
    simp [readTags,modes_tag] at h
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | 2,x::xs =>
    obtain ⟨a,b,c,d,rfl⟩ := byte_as_tag x
    simp [readTags,modes_tag] at h
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | 3,x::xs =>
    obtain ⟨a,b,c,d,rfl⟩ := byte_as_tag x
    simp [readTags,modes_tag] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | n+4,x::xs =>
    obtain ⟨a,b,c,d,rfl⟩ := byte_as_tag x
    cases e : readTags n xs with
    | none => simp [readTags,modes_tag,e] at h
    | some p =>
      obtain ⟨l,after⟩ := p
      simp [readTags,modes_tag,e] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨size,back⟩ := ih n (by omega) e
      simp [tags,size,back]

def readLe : List Byte → Option (Word × List Byte)
  | a :: b :: c :: d :: tail => some (quad a b c d,tail)
  | _ => none

theorem read_le (w : Word) (rest : List Byte) : readLe (le w ++ rest) = some (w,rest) := by
  simp only [le,List.cons_append,List.nil_append,readLe,quad_fields]

theorem le_exact {bs tail : List Byte} {w : Word} (h : readLe bs = some (w,tail)) :
    le w ++ tail = bs := by
  match bs with
  | a::b::c::d::rest =>
    rw [readLe] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [le_quad]
    rfl
  | [] | [_] | [_,_] | [_,_,_] => contradiction

def pack (ws : List Word) : List Byte :=
  if ws.length ≤ maxWords then
    let p := body ws
    le (BitVec.ofNat 32 (ws.length * 4)) ++ (tags p.1 ++ bytesOf p.2)
  else []

def unpack (bs : List Byte) : Option (List Word) := do
  let (size,after) ← readLe bs
  let n := size.toNat / 4
  if size.toNat % 4 ≠ 0 ∨ n > maxWords then none else
  let (ms,payloadBytes) ← readTags (n / 32) after
  let data ← wordsOf payloadBytes
  decodeBody n ms data

theorem parse_prefix {ws : List Word} (h : ws.length ≤ maxWords) (extra : List Byte) :
    unpack (pack ws ++ extra) =
      (wordsOf (bytesOf (body ws).2 ++ extra)).bind (decodeBody ws.length (body ws).1) := by
  have fits : ws.length * 4 < 2^32 := by unfold maxWords at h; omega
  have count := (body_roundtrip ws).1
  have tagOk := read_tags (body ws).1 (bytesOf (body ws).2 ++ extra)
  rw [count] at tagOk
  rw [pack, ite_eq_left h]
  dsimp only
  rw [List.append_assoc, List.append_assoc]
  simp [unpack, read_le, Nat.mod_eq_of_lt fits, Nat.not_lt.mpr h, tagOk]

theorem unpack_pack {ws : List Word} (h : ws.length ≤ maxWords) : unpack (pack ws) = some ws := by
  have e := parse_prefix h []
  rw [List.append_nil, List.append_nil, words_bytes, Option.bind_some, (body_roundtrip ws).2] at e
  exact e

theorem pack_unpack {bs : List Byte} {ws : List Word} (h : unpack bs = some ws) :
    pack ws = bs ∧ ws.length ≤ maxWords := by
  unfold unpack at h
  obtain ⟨⟨size,after⟩,start,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · contradiction
  rename_i fit
  obtain ⟨⟨ms,payloadBytes⟩,tagRead,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨data,wordRead,done⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨num,echo⟩ := body_exact done
  have cap : ws.length ≤ maxWords := by omega
  have sizeEq : ws.length * 4 = size.toNat := by omega
  have tagsEq := (tags_exact tagRead).2
  refine ⟨?_, cap⟩
  rw [pack, ite_eq_left cap, echo, sizeEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  dsimp only
  rw [bytes_words wordRead, tagsEq, le_exact start]

theorem accepts_iff (bs : List Byte) (ws : List Word) :
    unpack bs = some ws ↔ ws.length ≤ maxWords ∧ pack ws = bs := by
  constructor
  · intro h
    exact ⟨(pack_unpack h).2,(pack_unpack h).1⟩
  · rintro ⟨cap,rfl⟩
    exact unpack_pack cap

private theorem words_more (xs : List Word) (extra : List Byte) :
    wordsOf (bytesOf xs ++ extra) = (wordsOf extra).map (xs ++ ·) := by
  induction xs with
  | nil =>
    change wordsOf extra = (wordsOf extra).map ([] ++ ·)
    cases wordsOf extra <;> rfl
  | cons x xs ih =>
    change wordsOf (le x ++ bytesOf xs ++ extra) = _
    rw [List.append_assoc]
    simp only [le,List.cons_append,List.nil_append,wordsOf,quad_fields,ih]
    cases wordsOf extra <;> rfl

theorem group_suffix {m : Mode} {data g rest : List Word}
    (h : readGroup m data = some (g,rest)) (more : List Word) :
    readGroup m (data ++ more) = some (g,rest ++ more) := by
  obtain ⟨size,tagEq,bytes⟩ := read_exact h
  rw [← bytes, List.append_assoc, ← tagEq, read_write size]

theorem many_suffix {ms : List Mode} {data front tail : List Word}
    (h : readMany ms data = some (front,tail)) (more : List Word) :
    readMany ms (data ++ more) = some (front,tail ++ more) := by
  induction ms generalizing data front with
  | nil =>
    simp [readMany] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons m ms ih =>
    cases eg : readGroup m data with
    | none => simp [readMany,eg] at h
    | some p =>
      obtain ⟨g,after⟩ := p
      cases em : readMany ms after with
      | none => simp [readMany,eg,em] at h
      | some p =>
        obtain ⟨other,t⟩ := p
        simp [readMany,eg,em] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [readMany,group_suffix eg more,ih em]

theorem no_residual {bs extra : List Byte} {ws more : List Word}
    (first : unpack bs = some ws) (both : unpack (bs ++ extra) = some more) : extra = [] := by
  obtain ⟨rfl,cap⟩ := pack_unpack first
  rw [parse_prefix cap, words_more] at both
  cases ex : wordsOf extra with
  | none => simp [ex] at both
  | some added =>
    simp only [ex, Option.map_some, Option.bind_some] at both
    have addedBytes := (bytes_words ex).symm
    unfold decodeBody at both
    split at both
    · contradiction
    have read := many_suffix (many_roundtrip (xs := ws) (Nat.mul_div_le ws.length 32)).2.2 added
    unfold body at both
    simp [read] at both
    have empty : added = [] := List.length_eq_zero_iff.mp (by omega)
    rw [addedBytes, empty]
    rfl

theorem reject_trailing {bs : List Byte} {ws : List Word} (ok : unpack bs = some ws)
    {extra : List Byte} (nonempty : extra ≠ []) : unpack (bs ++ extra) = none := by
  cases e : unpack (bs ++ extra) with
  | none => rfl
  | some xs => exact False.elim (nonempty (no_residual ok e))

theorem reject_truncated {bs extra : List Byte} {ws : List Word}
    (ok : unpack (bs ++ extra) = some ws) (nonempty : extra ≠ []) : unpack bs = none := by
  cases e : unpack bs with
  | none => rfl
  | some xs => exact False.elim (nonempty (no_residual e ok))

theorem pack_oversize {ws : List Word} (large : maxWords < ws.length) : pack ws = [] := by
  rw [pack, ite_eq_right (Nat.not_le_of_gt large)]

theorem pack_length {ws : List Word} (cap : ws.length ≤ maxWords) :
    (pack ws).length = 4 + (ws.length / 32 + 3)/4 + 4 * (body ws).2.length := by
  have leLen : ∀ l : List Word, (bytesOf l).length = 4*l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      change (le x ++ bytesOf l).length = _
      rw [List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
      have four : (le x).length = 4 := rfl
      rw [four]
  rw [pack, ite_eq_left cap]
  dsimp only
  rw [List.length_append, List.length_append, leLen, tag_count, (body_roundtrip ws).1]
  have four : ∀ x, (le x).length = 4 := fun _ => rfl
  rw [four, Nat.add_assoc]

#print axioms source_inject
#print axioms bitmap_bits
#print axioms count_occupied
#print axioms inflate_shrink
#print axioms shrink_inflate
#print axioms fill_exact
#print axioms read_write
#print axioms read_exact
#print axioms many_exact
#print axioms tags_exact
#print axioms unpack_pack
#print axioms pack_unpack
#print axioms accepts_iff
#print axioms reject_trailing
#print axioms reject_truncated
#print axioms pack_length

end NC4.Sparse
