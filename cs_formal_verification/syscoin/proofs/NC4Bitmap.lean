import NC4Sparse
set_option autoImplicit false
set_option maxRecDepth 2048

namespace NC4.Sparse

/-- Bit i survives the Rust update exactly when it is set and some lower bit was set. -/
private theorem predecessor (x i : Nat) :
    (x &&& (x-1)).testBit i = true ↔
      x.testBit i = true ∧ ∃ j < i, x.testBit j = true := by
  rw [Nat.testBit_and, Bool.and_eq_true]
  induction i generalizing x with
  | zero =>
    simp only [Nat.testBit_zero, decide_eq_true_eq]
    constructor
    · rintro ⟨h,e⟩
      omega
    · rintro ⟨_,j,h,_⟩
      omega
  | succ i ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    by_cases odd : x % 2 = 1
    · have same : (x-1)/2 = x/2 := by omega
      rw [same]
      constructor
      · intro h
        exact ⟨h.1,0,Nat.zero_lt_succ _,Nat.mod_two_eq_one_iff_testBit_zero.mp odd⟩
      · intro h
        exact ⟨h.1,h.1⟩
    · have step : (x-1)/2 = x/2-1 := by omega
      rw [step, ih]
      constructor
      · rintro ⟨hit,j,lt,bit⟩
        exact ⟨hit,j+1,by omega,by rw [Nat.testBit_succ,bit]⟩
      · rintro ⟨hit,j,lt,bit⟩
        cases j with
        | zero => exact False.elim (odd (Nat.mod_two_eq_one_iff_testBit_zero.mpr bit))
        | succ j => exact ⟨hit,j,by omega,by rwa [Nat.testBit_succ] at bit⟩

def eraseFirst (m : Word) := m &&& (m - 1#32)

theorem clear_first_bit {m : Word} (hm : m ≠ 0#32) (i : Nat) :
    (eraseFirst m).getLsbD i = true ↔ m.getLsbD i = true ∧ m.ctz.toNat < i := by
  have one : 1#32 ≤ m := by
    have hz : m.toNat ≠ 0 := fun e => hm (BitVec.eq_of_toNat_eq e)
    rw [BitVec.le_def]
    change 1 ≤ m.toNat
    omega
  rw [← BitVec.testBit_toNat, eraseFirst, BitVec.toNat_and, BitVec.toNat_sub_of_le one]
  change (m.toNat &&& (m.toNat - 1)).testBit i = true ↔ _
  rw [predecessor, BitVec.testBit_toNat]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨j,hj,bit⟩
    rw [BitVec.testBit_toNat] at bit
    by_cases lt : j < m.ctz.toNat
    · rw [BitVec.getLsbD_false_of_lt_ctz lt] at bit
      contradiction
    · omega
  · intro lt
    exact ⟨_,lt,by rw [BitVec.testBit_toNat,BitVec.getLsbD_true_ctz_of_ne_zero hm]⟩

theorem ctz_in_range {m : Word} (hm : m ≠ 0#32) : m.ctz.toNat < 32 := by
  have h := BitVec.ctz_lt_iff_ne_zero.mpr hm
  rw [BitVec.lt_def] at h
  exact h

def selected (m : Word) (n : Nat) := (List.range n).filter m.getLsbD

theorem selected_first {m : Word} (hm : m ≠ 0#32) {n : Nat} (hn : m.ctz.toNat < n) :
    selected m n = m.ctz.toNat :: selected (eraseFirst m) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases lt : m.ctz.toNat < n
    · have same : (eraseFirst m).getLsbD n = m.getLsbD n := by
        rw [Bool.eq_iff_iff, clear_first_bit hm]
        simp [lt]
      have prior := ih lt
      unfold selected at prior ⊢
      rw [List.range_succ, List.filter_append, List.filter_append, prior, List.cons_append,
        List.filter_cons,List.filter_cons,same]
      rfl
    · have eq : n = m.ctz.toNat := by omega
      have earlier : selected m n = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have bound := List.mem_range.mp hj
        rw [BitVec.getLsbD_false_of_lt_ctz (by omega)]
        decide
      have later : selected (eraseFirst m) (n+1) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have bound := List.mem_range.mp hj
        rw [clear_first_bit hm]
        omega
      rw [later]
      unfold selected at earlier ⊢
      rw [List.range_succ,List.filter_append,earlier,List.nil_append,List.filter_cons,eq,
        BitVec.getLsbD_true_ctz_of_ne_zero hm,ite_eq_left rfl]
      rfl

/-- The loop may exit only with an empty bitmap. Fuel exhaustion on a nonzero
mask is an explicit failure, ruled out below for all 32-bit inputs. -/
def visit : Nat → Word → Option (List Nat)
  | 0, m => if m = 0#32 then some [] else none
  | n+1, m => if m = 0#32 then some [] else
      (visit n (eraseFirst m)).map (m.ctz.toNat :: ·)

theorem visit_fits {m : Word} {fuel : Nat} (room : (selected m 32).length ≤ fuel) :
    visit fuel m = some (selected m 32) := by
  induction fuel generalizing m with
  | zero =>
    by_cases z : m = 0#32
    · rw [visit,ite_eq_left z,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero room)]
    · rw [selected_first z (ctz_in_range z),List.length_cons] at room
      omega
  | succ n ih =>
    by_cases z : m = 0#32
    · subst m
      rw [visit,ite_eq_left rfl]
      have h : selected 0#32 32 = [] := List.filter_eq_nil_iff.mpr (by simp)
      rw [h]
    · have pos := selected_first z (ctz_in_range z)
      rw [pos,List.length_cons] at room
      rw [visit,ite_eq_right z,ih (Nat.le_of_succ_le_succ room),pos]
      rfl

theorem visit_mask (m : Word) : visit 32 m = some (selected m 32) := by
  apply visit_fits
  simpa only [selected,List.length_range] using List.length_filter_le m.getLsbD (List.range 32)

def atSlot (g : List Word) (i : Nat) : Word := g[i]?.getD 0#32

theorem selected_values {g : List Word} (size : g.length = 32) :
    (selected (occupied g) 32).map (atSlot g) = live g := by
  have allSlots : (List.range 32).map (atSlot g) = g := by
    apply List.ext_getElem (by simp [size])
    intro i _ h
    rw [List.getElem_map,List.getElem_range,atSlot,List.getElem?_eq_getElem h]
    rfl
  have mask : selected (occupied g) 32 = (List.range 32).filter (nz ∘ atSlot g) := by
    apply List.filter_congr
    intro i hi
    have h := List.mem_range.mp hi
    rw [occupied_bit g h, Function.comp_apply, atSlot, List.getElem?_eq_getElem (by omega)]
    rfl
  rw [mask,← List.filter_map, allSlots]
  rfl

theorem visit_values {g : List Word} (size : g.length = 32) :
    (visit 32 (occupied g)).map (List.map (atSlot g)) = some (live g) := by
  rw [visit_mask,Option.map_some,selected_values size]

theorem visit_order (m : Word) {indices : List Nat} (h : visit 32 m = some indices) :
    indices.Pairwise (· < ·) ∧ ∀ i, i ∈ indices ↔ i < 32 ∧ m.getLsbD i = true := by
  rw [visit_mask] at h
  have eq := Option.some.inj h
  subst indices
  exact ⟨List.Pairwise.filter _ List.pairwise_lt_range,
    fun i => by rw [selected,List.mem_filter,List.mem_range]⟩

theorem occupied_truth {g : List Word} (size : g.length = 32) {i : Nat} (hi : i < 32) :
    (occupied g).getLsbD i = true ↔ atSlot g i ≠ 0#32 := by
  rw [occupied_bit g hi, atSlot, List.getElem?_eq_getElem (by omega)]
  exact decide_eq_true_iff

/-- The word read for the kth visit belongs to the kth selected slot.
Only visited slots are nonzero. The data after the visits is exactly rest. -/
theorem bitmap_decode_iff {m : Word} {data g rest : List Word} :
    parse .sparse (m :: data) = some (g,rest) ↔
      g.length = 32 ∧ ∃ indices, visit 32 m = some indices ∧
        (∀ i, i ∈ indices ↔ i < 32 ∧ atSlot g i ≠ 0#32) ∧
        data = indices.map (atSlot g) ++ rest := by
  constructor
  · intro ok
    obtain ⟨size,echo⟩ := parse_exact ok
    rw [payload,List.cons_append] at echo
    obtain ⟨rfl,remainder⟩ := List.cons.inj echo
    refine ⟨size,_,visit_mask _,?_,?_⟩
    · intro i
      rw [selected,List.mem_filter,List.mem_range]
      exact and_congr_right (fun hi => occupied_truth size hi)
    · rw [selected_values size, remainder]
  · rintro ⟨size,indices,visited,support,rfl⟩
    have order := (visit_order m visited).2
    have eq : m = occupied g := by
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro i hi
      rw [Bool.eq_iff_iff, occupied_truth size hi]
      have same := (order i).symm.trans (support i)
      simpa only [hi,true_and] using same
    subst m
    rw [visit_mask] at visited
    obtain rfl := Option.some.inj visited
    rw [selected_values size,parse,occupied,bits_bitmap (by simpa using size) (by decide),fill_live]

def flag (b : Bool) (j : Nat) := (BitVec.ofBool b).setWidth 32 <<< j

theorem flag_bit (b : Bool) (i j : Nat) (hi : i < 32) :
    (flag b j).getLsbD i = (decide (i = j) && b) := by
  rw [flag,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBool]
  by_cases eq : i = j
  · subst j
    simp [hi]
  · by_cases lt : i < j
    · simp [lt,eq]
    · have hn : i - j ≠ 0 := by omega
      simp [hn,eq]

def insert (f : Nat → Bool) (m : Word) (j : Nat) := m ||| flag (f j) j

theorem fold_mask (f : Nat → Bool) (idx : List Nat) (seed : Word) (i : Nat) (hi : i < 32) :
    (idx.foldl (insert f) seed).getLsbD i =
      (seed.getLsbD i || (decide (i ∈ idx) && f i)) := by
  induction idx generalizing seed with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons,ih,insert,BitVec.getLsbD_or,flag_bit _ _ _ hi]
    by_cases eq : i = j
    · subst j
      cases f i <;> simp
    · simp [eq]

theorem occupied_fold {g : List Word} (size : g.length = 32) :
    (List.range 32).foldl (insert (fun i => nz (atSlot g i))) 0#32 = occupied g := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have mem : i ∈ List.range 32 := List.mem_range.mpr hi
  rw [fold_mask _ _ _ _ hi,Bool.eq_iff_iff,occupied_truth size hi]
  simp [mem,nz]

theorem high_word (x : Word) : x >>> 31 = (BitVec.ofBool (top x)).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBool]
  by_cases iz : i = 0
  · subst i
    simp [top]
  · rw [BitVec.getLsbD_of_ge x (31+i) (by omega)]
    simp [iz]

theorem or_fold (g : List Word) (seed : Word) :
    g.foldl (· ||| ·) seed = seed ||| bitOr g := by
  induction g generalizing seed with
  | nil => exact BitVec.or_zero.symm
  | cons x xs ih =>
    rw [List.foldl_cons, ih, BitVec.or_assoc]
    rfl

theorem source_low (g : List Word) : low g = true ↔ (g.foldl (· ||| ·) 0#32 >>> 31) = 0#32 := by
  rw [or_fold,BitVec.zero_or,high_word,low]
  cases (top (bitOr g)) <;> decide

theorem source_shrink {xs : List Word} (size : xs.length = 31) (last : Word)
    {j : Nat} (hj : j < 31) :
    (shrink (xs ++ [last]))[j]? = some (atSlot xs j ||| ((last >>> j) <<< 31)) := by
  rw [shrink_parts size, List.getElem?_zipWith, bits, List.getElem?_ofFn,
    dite_eq_left hj, atSlot, List.getElem?_eq_getElem (by omega)]
  exact congrArg some (source_inject _ last j)

theorem source_inflate {xs : List Word} (size : xs.length = 31) :
    inflate xs = xs.map (fun x => x &&& 0x7fffffff) ++
      [(List.range 31).foldl (fun m j => m ||| ((atSlot xs j >>> 31) <<< j)) 0#32] := by
  have feed : (fun (m : Word) (j : Nat) => m ||| ((atSlot xs j >>> 31) <<< j)) =
      insert (fun j => top (atSlot xs j)) := by
    funext m j
    rw [high_word]
    rfl
  have result : (List.range 31).foldl (insert (fun j => top (atSlot xs j))) 0#32 =
      bitmap (xs.map top) := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [fold_mask _ _ _ _ hi,bitmap_bit _ hi,List.getElem?_map]
    by_cases lt : i < 31
    · rw [atSlot,List.getElem?_eq_getElem (by omega)]
      simp [List.mem_range,lt]
    · rw [List.getElem?_eq_none (by omega)]
      simp [List.mem_range,lt]
  rw [feed,result]
  rfl

/- Check all 256 packed tag bytes in the kernel. The slot positions are
0,2,4,6. Zero padding in a partial byte is precisely unused dense codes. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem source_tags : ∀ x : Byte,
    let ms := modes x
    let a := (code ms.1).setWidth 8
    let b := (code ms.2.1).setWidth 8
    let c := (code ms.2.2.1).setWidth 8
    let d := (code ms.2.2.2).setWidth 8
    x = (a ||| (b <<< 2) ||| (c <<< 4) ||| (d <<< 6)) ∧
    a = (x &&& 3#8) ∧ b = ((x >>> 2) &&& 3#8) ∧
    c = ((x >>> 4) &&& 3#8) ∧ d = ((x >>> 6) &&& 3#8) ∧
    ((x >>> 2 = 0#8) ↔ ms.2.1 = .dense ∧ ms.2.2.1 = .dense ∧ ms.2.2.2 = .dense) ∧
    ((x >>> 4 = 0#8) ↔ ms.2.2.1 = .dense ∧ ms.2.2.2 = .dense) ∧
    ((x >>> 6 = 0#8) ↔ ms.2.2.2 = .dense) := by decide +kernel

#print axioms clear_first_bit
#print axioms visit_mask
#print axioms selected_values
#print axioms visit_values
#print axioms visit_order
#print axioms bitmap_decode_iff
#print axioms occupied_fold
#print axioms source_low
#print axioms source_shrink
#print axioms source_inflate
#print axioms source_tags

end NC4.Sparse
