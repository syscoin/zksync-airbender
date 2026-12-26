import NC4Classify

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace NC4.Sparse.GroupPilot

def blank : List Word := List.replicate 32 0#32

private theorem slot_write {g : List Word} (size : g.length = 32) {j : Nat}
    (hj : j < 32) (x : Word) (i : Nat) :
    atSlot (g.set j x) i = if j = i then x else atSlot g i := by
  rw [atSlot,List.getElem?_set,ite_eq_left (show j < g.length from by omega)]
  split <;> rfl

private theorem slot_blank (i : Nat) : atSlot blank i = 0#32 := by
  rw [atSlot,blank,List.getElem?_replicate]
  split <;> rfl

private theorem same_slots {a b : List Word} (sa : a.length = 32) (sb : b.length = 32)
    (h : ∀ i, i < 32 → atSlot a i = atSlot b i) : a = b := by
  apply List.ext_getElem (by omega)
  intro i ha hb
  simpa only [atSlot,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,
    Option.getD_some] using h i (by omega)

/- A failed next() returns none immediately. The input suffix is returned on success. -/
abbrev Write := List Word → Nat → Word → List Word

def consume (put : Write) : List Nat → List Word → List Word → Read
  | [], g, data => some (g,data)
  | _ :: _, _, [] => none
  | i :: ids, g, w :: data => consume put ids (put g i w) data

def foldWrites (put : Write) (words : List Word) (g : List Word) (ids : List Nat) :=
  ids.foldl (fun a j => put a j (atSlot words j)) g

private theorem consume_from (put : Write) (data g : List Word) (start count : Nat)
    (bound : start ≤ data.length) :
    consume put (List.range' start count) g (data.drop start) =
    if start + count ≤ data.length then
      some (foldWrites put (data.take (start + count)) g (List.range' start count),
            data.drop (start + count))
    else none := by
  induction count generalizing start g with
  | zero => rw [Nat.add_zero,ite_eq_left bound,List.range'_zero]; rfl
  | succ n ih =>
    by_cases h : start < data.length
    · have slot : atSlot (data.take (start + (n+1))) start = data[start] := by
        rw [atSlot,List.getElem?_eq_getElem (by simp; omega),List.getElem_take]
        rfl
      rw [List.range'_succ,List.drop_eq_getElem_cons h,consume,ih _ _ h,
        show start+1+n = start+(n+1) by omega,foldWrites,foldWrites,List.foldl_cons,slot]
    · rw [List.range'_succ,List.drop_eq_nil_of_le (by omega),consume,ite_eq_right (by omega)]

theorem consume_exact (put : Write) (data g : List Word) (n : Nat) :
    consume put (List.range n) g data =
      if n ≤ data.length then some (foldWrites put (data.take n) g (List.range n),data.drop n)
      else none := by
  simpa only [← List.range_eq_range',Nat.zero_add,List.drop_zero] using
    consume_from put data g 0 n (Nat.zero_le _)

def direct : Write := fun g j w => g.set j w

def compactWrite (slot shift : Nat) : Write := fun g j w =>
  let g := g.set j (w &&& 0x7fffffff)
  g.set slot (atSlot g slot ||| ((w >>> shift) <<< j))

def compact := compactWrite 31 31

def gather (words : List Word) (j : Nat) := (atSlot words j >>> 31) <<< j

private theorem placed (words : List Word) (n : Nat) (hn : n ≤ 32) :
    let g := foldWrites direct words blank (List.range n)
    g.length = 32 ∧ ∀ i, i < n → atSlot g i = atSlot words i := by
  induction n with
  | zero => exact ⟨rfl, fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨size,positions⟩ := ih (by omega)
    simp only [List.range_succ,foldWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,
      direct,List.length_set] at *
    refine ⟨size,?_⟩
    intro i hi
    rw [slot_write size hn]
    split
    · subst i; rfl
    · exact positions i (by omega)

theorem dense_exact {words : List Word} (size : words.length = 32) :
    foldWrites direct words blank (List.range 32) = words := by
  obtain ⟨h,k⟩ := placed words 32 (by decide)
  exact same_slots h size k

private theorem restored (words : List Word) (n : Nat) (hn : n ≤ 31) :
    let g := foldWrites compact words blank (List.range n)
    g.length = 32 ∧
    (∀ i, i < n → atSlot g i = (atSlot words i &&& 0x7fffffff)) ∧
    atSlot g 31 = (List.range n).foldl (fun m j => m ||| gather words j) 0#32 := by
  induction n with
  | zero => exact ⟨rfl, fun i h => by omega,slot_blank _⟩
  | succ n ih =>
    obtain ⟨size,positions,last⟩ := ih (by omega)
    simp only [List.range_succ,foldWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,
      compact,compactWrite,List.length_set] at *
    refine ⟨size,?_,?_⟩
    · intro i hi
      rw [slot_write (List.length_set.trans size) (by decide),ite_eq_right (by omega),
        slot_write size (by omega)]
      split
      · subst i; rfl
      · exact positions i (by omega)
    · rw [slot_write (List.length_set.trans size) (by decide),ite_eq_left rfl,
        slot_write size (by omega),ite_eq_right (by omega),last]
      rfl

theorem compact_exact {words : List Word} (size : words.length = 31) :
    foldWrites compact words blank (List.range 31) = inflate words := by
  obtain ⟨h,k,l⟩ := restored words 31 (by decide)
  apply same_slots h (inflate_length size)
  intro i hi
  rw [source_inflate size]
  by_cases lt : i < 31
  · rw [k i lt,atSlot,atSlot,List.getElem?_eq_getElem (by simp [size]; omega),
      List.getElem?_eq_getElem (by simp [size]; omega),List.getElem_append_left (by simp [size,lt]),
      List.getElem_map]
    rfl
  · have eq : i = 31 := by omega
    subst i
    rw [l,atSlot,List.getElem?_eq_getElem (by simp [size]),
      List.getElem_append_right (by simp [size])]
    simp [size,gather]

/- The fuel bounds the number of occupied slots. The nonzero branch reads
   before placing a word and clearing the low set bit. -/
def drive : Nat → Word → List Word → List Word → Read
  | 0, m, g, data => if m = 0#32 then some (g,data) else none
  | n+1, m, g, data => if m = 0#32 then some (g,data) else
    match data with
    | [] => none
    | w :: ws => if w = 0#32 then none else
        drive n (m &&& (m - 1#32)) (g.set m.ctz.toNat w) ws

private def scatter : List Nat → List Word → List Word → Read
  | [], g, data => some (g,data)
  | _ :: _, _, [] => none
  | i :: js, g, w :: ws => if w = 0#32 then none else scatter js (g.set i w) ws

private theorem drive_exact {fuel : Nat} {m : Word} (g data : List Word)
    (room : (selected m 32).length ≤ fuel) :
    drive fuel m g data = scatter (selected m 32) g data := by
  induction fuel generalizing m g data with
  | zero =>
    by_cases z : m = 0#32
    · rw [drive,ite_eq_left z,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero room),scatter]
    · rw [selected_first z (ctz_in_range z),List.length_cons] at room
      omega
  | succ n ih =>
    by_cases z : m = 0#32
    · subst m
      have empty : selected 0#32 32 = [] := List.filter_eq_nil_iff.mpr (by simp)
      rw [drive.eq_def,empty,scatter]; rfl
    · have pos := selected_first z (ctz_in_range z)
      rw [pos,List.length_cons] at room
      rw [drive.eq_def,pos]
      dsimp only
      rw [ite_eq_right z]
      cases data with
      | nil => rfl
      | cons w ws =>
        rw [scatter]
        dsimp only
        split
        · rfl
        · exact ih _ _ (Nat.le_of_succ_le_succ room)

private theorem scatter_iff {ids : List Nat} {g data out rest : List Word}
    (size : g.length = 32) (uniq : ids.Nodup) (bound : ∀ i ∈ ids, i < 32) :
    scatter ids g data = some (out,rest) ↔
      out.length = 32 ∧ (∀ i ∈ ids, atSlot out i ≠ 0#32) ∧
      (∀ i, i < 32 → i ∉ ids → atSlot out i = atSlot g i) ∧
      data = ids.map (atSlot out) ++ rest := by
  induction ids generalizing data g with
  | nil =>
    simp [scatter]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨size,fun _ _ => rfl,rfl⟩
    · rintro ⟨sz,kept,rfl⟩
      exact ⟨(same_slots sz size kept).symm,rfl⟩
  | cons j js ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp uniq
    have hj := bound j List.mem_cons_self
    have inside : ∀ i ∈ js, i < 32 := fun i h => bound i (List.mem_cons_of_mem j h)
    constructor
    · intro h
      cases data with
      | nil => contradiction
      | cons w ws =>
        rw [scatter] at h
        split at h
        · contradiction
        rename_i liveWord
        obtain ⟨sz,nz,kept,remaining⟩ := (ih (List.length_set.trans size) nodup inside).mp h
        have wrote := kept j hj fresh
        rw [slot_write size hj,ite_eq_left rfl] at wrote
        refine ⟨sz,?_,?_,?_⟩
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | later
          · rwa [wrote]
          · exact nz i later
        · intro i hi miss
          simp only [List.mem_cons,not_or] at miss
          rw [kept i hi miss.2,slot_write size hj,ite_eq_right (Ne.symm miss.1)]
        · rw [List.map_cons,List.cons_append,wrote,remaining]
    · rintro ⟨sz,nz,kept,rfl⟩
      rw [List.map_cons,List.cons_append,scatter,ite_eq_right (nz j List.mem_cons_self)]
      refine (ih (List.length_set.trans size) nodup inside).mpr
        ⟨sz,fun i hi => nz i (List.mem_cons_of_mem j hi),?_,rfl⟩
      intro i hi miss
      rw [slot_write size hj]
      split
      · subst i; rfl
      · rename_i ne
        exact kept i hi (by simp [miss,Ne.symm ne])

theorem sparse_exact (m : Word) (data : List Word) :
    drive 32 m blank data = parse .sparse (m :: data) := by
  have room : (selected m 32).length ≤ 32 := by
    simpa only [selected,List.length_range] using List.length_filter_le m.getLsbD (List.range 32)
  have uniq : (selected m 32).Nodup := List.filter_sublist.nodup List.nodup_range
  have bound : ∀ i ∈ selected m 32, i < 32 := fun i h =>
    List.mem_range.mp (List.mem_filter.mp h).1
  rw [drive_exact _ _ room]
  apply Option.ext
  rintro ⟨out,rest⟩
  rw [scatter_iff rfl uniq bound,bitmap_decode_iff]
  constructor
  · rintro ⟨sz,nz,kept,remaining⟩
    refine ⟨sz,_,visit_mask m,?_,remaining⟩
    intro i
    constructor
    · exact fun h => ⟨bound i h,nz i h⟩
    · rintro ⟨hi,liveWord⟩
      by_cases mem : i ∈ selected m 32
      · exact mem
      · exact False.elim (liveWord ((kept i hi mem).trans (slot_blank i)))
  · rintro ⟨sz,ids,vis,support,remaining⟩
    rw [visit_mask] at vis
    obtain rfl := Option.some.inj vis
    refine ⟨sz,fun i h => ((support i).mp h).2,?_,remaining⟩
    intro i hi miss
    rw [slot_blank]
    by_cases zero : atSlot out i = 0#32
    · exact zero
    · exact False.elim (miss ((support i).mpr ⟨hi,zero⟩))


/- One exact grammar from tag selection through appending the group.
   The source check includes the classifier projection and every early return. -/
structure Reader where
  denseTag : Nat
  compactTag : Nat
  count : Nat
  slot : Nat
  shift : Nat
  sparseTag : Nat
  deriving Lean.ToExpr

def source : String := include_str "group.rs"

def render (p : Reader) : String :=
  "        let mode = (tags[i / 4] >> (2 * (i % 4))) & 3;\n" ++
  "        let mut group = [0; 32];\n        match mode {\n            " ++
  toString p.denseTag ++ " => {\n" ++
  "                for word in &mut group {\n                    *word = data.next()?;\n" ++
  "                }\n            }\n            " ++ toString p.compactTag ++ " => {\n" ++
  "                for j in 0.." ++ toString p.count ++ " {\n" ++
  "                    let word = data.next()?;\n                    group[j] = word & 0x7fff_ffff;\n" ++
  "                    group[" ++ toString p.slot ++ "] |= (word >> " ++ toString p.shift ++
  ") << j;\n                }\n            }\n            " ++ toString p.sparseTag ++ " => {\n" ++
  "                let mut map = data.next()?;\n                while map != 0 {\n" ++
  "                    let word = data.next()?;\n                    if word == 0 {\n" ++
  "                        return None;\n                    }\n" ++
  "                    group[map.trailing_zeros() as usize] = word;\n" ++
  "                    map &= map - 1;\n                }\n            }\n" ++
  "            _ => {}\n        }\n        if classify(&group).0 != mode {\n" ++
  "            return None;\n        }\n        out.extend_from_slice(&group);\n"

def propose (s : String) : Option Reader := do
  let nums := (s.splitToList fun c => !c.isDigit).filterMap String.toNat?
  let [4,2,4,3,0,32,d,c,0,n,0,7,k,h,b,0,0,1,0] := nums | none
  let p : Reader := ⟨d,c,n,k,h,b⟩
  guard (render p == s)
  pure p

elab "groupProgram" : term => do
  let some p := propose source | throwError "unsupported group syntax"
  return Lean.toExpr p

def reader : Reader := groupProgram

def valid (p : Reader) : Bool :=
  p.count ≤ p.slot && p.slot < 32 && p.shift < 32 &&
  [p.denseTag,p.compactTag,p.sparseTag].all (· < 256)

def checked (text : String) (p : Reader) : Option Reader :=
  if render p = text ∧ valid p then some p else none

def raw (p : Reader) (mode : Byte) (data : List Word) : Read :=
  if mode.toNat = p.denseTag then consume direct (List.range 32) blank data
  else if mode.toNat = p.compactTag then
    consume (compactWrite p.slot p.shift) (List.range p.count) blank data
  else if mode.toNat = p.sparseTag then
    match data with
    | [] => none
    | m :: tail => drive 32 m blank tail
  else some (blank,data)

def execute (p : Reader) (classifyFn : List Word → Option (Byte × Word))
    (mode : Byte) (data : List Word) : Read := do
  let (g,rest) ← raw p mode data
  let (actual,_) ← classifyFn g
  if actual ≠ mode then none else some (g,rest)

def read (mode : Byte) (data : List Word) : Read :=
  (checked source reader).bind fun p =>
    execute p (fun g => (Pilot.checked Pilot.source Pilot.program).bind
      (fun cert => Pilot.run cert g)) mode data

abbrev tagByte (m : Mode) := (code m).setWidth 8

theorem raw_exact (mode : Mode) (data : List Word) :
    raw reader (tagByte mode) data = parse mode data := by
  cases mode with
  | dense =>
    change consume direct (List.range 32) blank data = _
    rw [consume_exact,parse]
    split
    · rename_i room
      rw [dense_exact (by simp [room])]
    · rfl
  | compact =>
    change consume compact (List.range 31) blank data = _
    rw [consume_exact,parse]
    split
    · rename_i room
      rw [compact_exact (by simp [room])]
    · rfl
  | sparse =>
    cases data with
    | nil => rfl
    | cons m tail => exact sparse_exact m tail
  | zero => rfl

private theorem tag_eq (a b : Mode) : tagByte a = tagByte b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem matched : render reader = source := by decide +kernel

theorem correspondence (mode : Mode) (data : List Word) :
    read (tagByte mode) data = readGroup mode data := by
  rw [read,checked,ite_eq_left ⟨matched,by decide +kernel⟩,Option.bind_some]
  unfold execute readGroup
  rw [raw_exact]
  cases e : parse mode data with
  | none => rfl
  | some pair =>
    obtain ⟨g,rest⟩ := pair
    have size := (parse_exact e).1
    change ((Pilot.checked Pilot.source Pilot.program).bind (fun cert => Pilot.run cert g)).bind
      (fun pair => if pair.1 ≠ tagByte mode then none else some (g,rest)) =
        (if classify g = mode then some (g,rest) else none)
    rw [Pilot.correspondence size,Option.bind_some]
    change (if tagByte (classify g) ≠ tagByte mode then none else some (g,rest)) = _
    simp only [Ne,tag_eq,ite_not]

theorem success_iff {mode : Mode} {data g rest : List Word} :
    read (tagByte mode) data = some (g,rest) ↔
      g.length = 32 ∧ classify g = mode ∧ writeGroup g ++ rest = data := by
  rw [correspondence]
  exact ⟨read_exact,by rintro ⟨size,rfl,rfl⟩; exact read_write size rest⟩

theorem failure_iff (mode : Mode) (data : List Word) :
    read (tagByte mode) data = none ↔
      ¬ ∃ g rest, g.length = 32 ∧ classify g = mode ∧ writeGroup g ++ rest = data := by
  constructor
  · rintro h ⟨g,rest,ok⟩
    rw [success_iff.mpr ok] at h
    contradiction
  · intro h
    cases e : read (tagByte mode) data with
    | none => rfl
    | some pair =>
      obtain ⟨g,rest⟩ := pair
      exact False.elim (h ⟨g,rest,success_iff.mp e⟩)

def slotMode (tag : Byte) (i : Nat) : Mode :=
  let ms := modes tag
  match i % 4 with
  | 0 => ms.1
  | 1 => ms.2.1
  | 2 => ms.2.2.1
  | _ => ms.2.2.2

theorem from_tag (tag : Byte) (index : Nat) (data : List Word) :
    read ((tag >>> (2 * (index % 4))) &&& 3#8) data = readGroup (slotMode tag index) data := by
  have extracted : tagByte (slotMode tag index) = ((tag >>> (2 * (index % 4))) &&& 3#8) := by
    obtain ⟨_,a,b,c,d,_⟩ := source_tags tag
    have rem : index % 4 = 0 ∨ index % 4 = 1 ∨ index % 4 = 2 ∨ index % 4 = 3 := by omega
    unfold slotMode
    rcases rem with h|h|h|h <;> rw [h]
    · simpa using a
    · exact b
    · exact c
    · exact d
  rw [← extracted,correspondence]


theorem mask_step_safe {m : Word} (nonzero : m ≠ 0#32) :
    m.ctz.toNat < 32 ∧ 1 ≤ m.toNat ∧
    (selected (eraseFirst m) 32).length + 1 = (selected m 32).length := by
  have pos : m.toNat ≠ 0 := fun h => nonzero (BitVec.eq_of_toNat_eq h)
  exact ⟨ctz_in_range nonzero,by omega,by rw [selected_first nonzero (ctz_in_range nonzero)]; rfl⟩

/- The caller supplies an in-bounds tag and enough reserved output capacity.
   No claim about allocation, outer loop bounds or tail validation. -/
def step (tags : List Byte) (i : Nat) (out data : List Word)  : Read :=
  tags[i / 4]?.bind fun tag =>
    (read ((tag >>> (2 * (i % 4))) &&& 3#8) data).map fun p => (out ++ p.1,p.2)

theorem step_exact (tags : List Byte) (i : Nat) (out data : List Word)
    (bound : i / 4 < tags.length) :
    step tags i out data =
      (readGroup (slotMode tags[i / 4] i) data).map (fun p => (out ++ p.1,p.2)) := by
  rw [step,List.getElem?_eq_getElem bound,Option.bind_some,from_tag]

/- Evaluate the two certificates once before the kernel test vectors. -/
def eval (mode : Byte) (data : List Word) :=
  execute reader (Pilot.run Pilot.program) mode data

theorem checked_eval (mode : Byte) (data : List Word) : read mode data = eval mode data := by
  rw [read,checked,ite_eq_left ⟨matched,by decide +kernel⟩,Option.bind_some,
    Pilot.checked,ite_eq_left ⟨Pilot.matched,by decide +kernel⟩]
  rfl

theorem boundary_cases :
    eval 0 (List.replicate 32 0x80000000 ++ [99]) = some (List.replicate 32 0x80000000,[99]) ∧
    eval 1 (List.replicate 31 0x80000001 ++ [99]) = some (List.replicate 31 1 ++ [0x7fffffff],[99]) ∧
    eval 2 [0x80000001,7,9,0,88] = some (7 :: List.replicate 30 0 ++ [9],[0,88]) ∧
    eval 3 [42,0] = some (blank,[42,0]) ∧
    eval 0 (List.replicate 31 0x80000000) = none ∧
    eval 1 (List.replicate 30 1) = none ∧
    eval 2 [] = none ∧
    eval 2 [0x80000001,7] = none ∧
    eval 2 [3,7,0] = none ∧
    eval 2 [0,77] = none ∧
    eval 2 (0x3fffffff :: List.replicate 30 1) = none ∧
    eval 2 (0x7fffffff :: 0x80000000 :: List.replicate 30 1) = none ∧
    eval 0 (List.replicate 32 1) = none ∧
    eval 1 (List.replicate 31 0) = none ∧
    eval 2 (0xffffffff :: List.replicate 32 1) = none := by decide +kernel

#print axioms matched
#print axioms mask_step_safe
#print axioms raw_exact
#print axioms correspondence
#print axioms success_iff
#print axioms failure_iff
#print axioms from_tag
#print axioms step_exact
#print axioms checked_eval
#print axioms boundary_cases
end NC4.Sparse.GroupPilot
