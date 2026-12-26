import NC4Group

/-!
Sparse unpack, full_statement_verifier/src/native_sidecar/sparse.rs:59–116.
The outer control flow is a manual value-level projection. GroupPilot.read
checks the exact inner source fragment and classifier. We model ordinary
integer sizes at the 2 MiB bound and successful reservation of output space.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace NC4.Sparse.ManyPilot

/-- `left` is determined before entering the loop. The data cursor advances
only through the group reader. The zero branch still advances the index. -/
def run (ts : List Byte) : Nat → Nat → List Word → List Word → Read
  | _, 0, out, data => some (out,data)
  | i, left+1, out, data => do
    let (next,rest) ← GroupPilot.step ts i out data
    run ts (i+1) left next rest

theorem slot {ms : List Mode} {i : Nat} {m : Mode} (atMode : ms[i]? = some m) :
    ∃ b, (tags ms)[i / 4]? = some b ∧ GroupPilot.slotMode b i = m := by
  have bound : i < ms.length := (List.getElem?_eq_some_iff.mp atMode).choose
  induction ms using tags.induct generalizing i with
  | case1 => contradiction
  | case2 a =>
    have hi : i = 0 := by simp at bound; omega
    subst i
    simp [tags,GroupPilot.slotMode,modes_tag] at atMode ⊢
    exact atMode
  | case3 a b =>
    have hi : i = 0 ∨ i = 1 := by simp at bound; omega
    rcases hi with rfl|rfl <;> simp [tags,GroupPilot.slotMode,modes_tag] at atMode ⊢ <;> exact atMode
  | case4 a b c =>
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by simp at bound; omega
    rcases hi with rfl|rfl|rfl <;> simp [tags,GroupPilot.slotMode,modes_tag] at atMode ⊢ <;> exact atMode
  | case5 a b c d rest ih =>
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ ∃ j, i = j+4 := by
      by_cases small : i < 4
      · omega
      · exact .inr (.inr (.inr (.inr ⟨i-4,by omega⟩)))
    rcases hi with rfl|rfl|rfl|rfl|⟨j,rfl⟩
    · simp [tags,GroupPilot.slotMode,modes_tag] at atMode ⊢; exact atMode
    · simp [tags,GroupPilot.slotMode,modes_tag] at atMode ⊢; exact atMode
    · simp [tags,GroupPilot.slotMode,modes_tag] at atMode ⊢; exact atMode
    · simp [tags,GroupPilot.slotMode,modes_tag] at atMode ⊢; exact atMode
    · simp only [List.getElem?_cons_succ] at atMode
      obtain ⟨w,ok,slotEq⟩ := ih atMode (by simp at bound; omega)
      refine ⟨w,?_,?_⟩
      · rw [tags,show (j+4)/4 = j/4+1 by omega,List.getElem?_cons_succ,ok]
      · unfold GroupPilot.slotMode
        rw [show (j+4)%4 = j%4 by omega]
        exact slotEq

theorem indexed {ms : List Mode} {i : Nat} {m : Mode}
    (atMode : ms[i]? = some m) (out data : List Word) :
    GroupPilot.step (tags ms) i out data =
      (readGroup m data).map (fun pair => (out ++ pair.1,pair.2)) := by
  obtain ⟨b,atByte,rfl⟩ := slot atMode
  simp [GroupPilot.step,atByte,GroupPilot.from_tag]

/-- A prefix may end at any lane of a packed tag byte. The output prefix
and data remainder are arbitrary, including inputs that fail midway. -/
theorem loop (before todo : List Mode) (out data : List Word) :
    run (tags (before ++ todo)) before.length todo.length out data =
      (readMany todo data).map (fun pair => (out ++ pair.1,pair.2)) := by
  induction todo generalizing before out data with
  | nil => simp [run,readMany]
  | cons m ms ih =>
    have atMode : (before ++ m::ms)[before.length]? = some m := by
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
    rw [List.length_cons,run,indexed atMode,readMany]
    cases got : readGroup m data with
    | none => rfl
    | some pair =>
      obtain ⟨g,rest⟩ := pair
      have next := ih (before ++ [m]) (out ++ g) rest
      simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
        List.length_cons,List.length_nil,Nat.zero_add] at next
      cases er : readMany ms rest <;> simp [next,er]

theorem groups (ms : List Mode) (data : List Word) :
    run (tags ms) 0 ms.length [] data = readMany ms data := by
  simpa using loop [] ms [] data

theorem rejected (ms : List Mode) (data : List Word) :
    run (tags ms) 0 ms.length [] data = none ↔ readMany ms data = none := by
  rw [groups]

theorem arbitrary_suffix {ms : List Mode} {data front tail : List Word}
    (ok : run (tags ms) 0 ms.length [] data = some (front,tail)) (more : List Word) :
    front.length = 32 * ms.length ∧
    run (tags ms) 0 ms.length [] (data ++ more) = some (front,tail ++ more) := by
  rw [groups] at ok ⊢
  exact ⟨(many_exact ok).1,many_suffix ok more⟩

def padding (n : Nat) (ts : List Byte) : Bool :=
  if n % 4 = 0 then true else
    match ts.getLast? with
    | none => false
    | some b => decide (b >>> (2*(n%4)) = 0#8)

/-- The checked split and padding guard operate on the tag bytes alone.
No mode list is available to the interpreter. -/
def splitTags (n : Nat) (bs : List Byte) : Option (List Byte × List Byte) :=
  let size := (n + 3)/4
  if size ≤ bs.length ∧ padding n (bs.take size) = true
    then some (bs.take size,bs.drop size)
    else none

private theorem pad_cons (n : Nat) (x : Byte) (bs : List Byte)
    (fit : (n+3)/4 ≤ bs.length) :
    padding (n+4) (x :: bs.take ((n+3)/4)) = padding n (bs.take ((n+3)/4)) := by
  rw [padding,padding,show (n+4)%4 = n%4 by omega]
  by_cases z : n%4 = 0
  · simp [z]
  · cases ht : bs.take ((n+3)/4) with
    | nil =>
      have := congrArg List.length ht
      rw [List.length_take,List.length_nil] at this
      omega
    | cons => rw [List.getLast?_cons_cons]

private theorem split_cons (n : Nat) (x : Byte) (bs : List Byte) :
    splitTags (n+4) (x :: bs) = (splitTags n bs).map (fun pair => (x::pair.1,pair.2)) := by
  simp only [splitTags,show (n+4+3)/4 = (n+3)/4+1 by omega,List.length_cons,
    Nat.succ_le_succ_iff,List.take_succ_cons,List.drop_succ_cons]
  by_cases fit : (n+3)/4 ≤ bs.length
  · rw [pad_cons n x bs fit]
    split <;> rfl
  · simp [fit]

private theorem partial_one (x : Byte) (bs : List Byte) :
    splitTags 1 (x :: bs) = (readTags 1 (x::bs)).map (fun pair => (tags pair.1,pair.2)) := by
  obtain ⟨a,b,c,d,rfl⟩ := byte_as_tag x
  have z := (source_tags (tag a b c d)).2.2.2.2.2.1
  rw [modes_tag] at z
  rw [readTags,modes_tag]
  simp [splitTags,padding,z]
  split
  · rename_i h; obtain ⟨rfl,rfl,rfl⟩ := h; rfl
  · rfl

private theorem partial_two (x : Byte) (bs : List Byte) :
    splitTags 2 (x :: bs) = (readTags 2 (x::bs)).map (fun pair => (tags pair.1,pair.2)) := by
  obtain ⟨a,b,c,d,rfl⟩ := byte_as_tag x
  have z := (source_tags (tag a b c d)).2.2.2.2.2.2.1
  rw [modes_tag] at z
  rw [readTags,modes_tag]
  simp [splitTags,padding,z]
  split
  · rename_i h; obtain ⟨rfl,rfl⟩ := h; rfl
  · rfl

private theorem partial_three (x : Byte) (bs : List Byte) :
    splitTags 3 (x :: bs) = (readTags 3 (x::bs)).map (fun pair => (tags pair.1,pair.2)) := by
  obtain ⟨a,b,c,d,rfl⟩ := byte_as_tag x
  have z := (source_tags (tag a b c d)).2.2.2.2.2.2.2
  rw [modes_tag] at z
  rw [readTags,modes_tag]
  simp [splitTags,padding,z]
  split
  · rename_i h; subst d; rfl
  · rfl

theorem split_exact (n : Nat) (bs : List Byte) :
    splitTags n bs = (readTags n bs).map (fun pair => (tags pair.1,pair.2)) := by
  induction n using Nat.strongRecOn generalizing bs with
  | ind n ih =>
  match n,bs with
  | 0,bs => simp [splitTags,padding,readTags,tags]
  | n+1,[] =>
    have bad : ¬(n+1+3)/4 ≤ 0 := by omega
    simp [splitTags,readTags,bad]
  | 1,x::bs => exact partial_one x bs
  | 2,x::bs => exact partial_two x bs
  | 3,x::bs => exact partial_three x bs
  | n+4,x::bs =>
    obtain ⟨a,b,c,d,rfl⟩ := byte_as_tag x
    rw [split_cons,ih n (by omega),readTags,modes_tag]
    cases readTags n bs <;> rfl

/-- The chunk view retains the incomplete byte suffix until the explicit
tail guard. Each 4-byte chunk denotes the existing little-endian quad. -/
def chunk : List Byte → List Word × List Byte
  | a::b::c::d::rest =>
    let (ws,tail) := chunk rest
    (quad a b c d :: ws,tail)
  | tail => ([],tail)

theorem chunk_exact (bs : List Byte) :
    wordsOf bs = if (chunk bs).2 = [] then some (chunk bs).1 else none := by
  induction bs using wordsOf.induct with
  | case1 => rfl
  | case2 a b c d rest ih =>
    rw [wordsOf,chunk,ih]
    dsimp only
    split <;> rfl
  | case3 bs _short bad =>
    match bs with
    | [] => rfl
    | [_] => rfl
    | [_,_] => rfl
    | [_,_,_] => rfl
    | _::_::_::_::_ => exact False.elim (bad _ _ _ _ _ rfl)

def payload (n : Nat) (ts bs : List Byte) : Option (List Word) := do
  let (data,tail) := chunk bs
  if tail ≠ [] ∨ data.length > n then none else
  let (out,rest) ← run ts 0 (n/32) [] data
  if rest.length ≠ n%32 then none else some (out ++ rest)

theorem payload_exact {n : Nat} {ms : List Mode} (len : ms.length = n / 32)
    (bs : List Byte) :
    payload n (tags ms) bs = (wordsOf bs).bind (decodeBody n ms) := by
  rw [chunk_exact]
  unfold payload
  cases chunk bs with
  | mk data tail =>
    by_cases short : tail = []
    · by_cases long : data.length > n
      · simp [short,decodeBody,long]
      · have eq := groups ms data
        rw [len] at eq
        cases p : readMany ms data with
        | none => simp [short,long,eq,p,decodeBody,len]
        | some pair =>
          obtain ⟨out,rest⟩ := pair
          simp [short,long,eq,p,decodeBody,len]
    · simp [short]

/-- Projection of sparse.rs:59–116, with successful allocation. The header
is a little-endian size in bytes. Packed tag extraction and the advancing
counter use the original tag slice, not the spec's decoded mode list. -/
def decode (bs : List Byte) : Option (List Word) := do
  let (size,after) ← readLe bs
  if size.toNat % 4 ≠ 0 ∨ size.toNat / 4 > maxWords then none else
  let n := size.toNat / 4
  let (ts,bytes) ← splitTags (n/32) after
  payload n ts bytes

theorem decode_exact (bs : List Byte) : decode bs = unpack bs := by
  unfold decode unpack
  cases readLe bs with
  | none => rfl
  | some pair =>
    obtain ⟨size,after⟩ := pair
    simp only [split_exact,bind,Option.bind]
    split
    · rfl
    · cases h : readTags (size.toNat / 4 / 32) after with
      | none => rfl
      | some pair =>
        obtain ⟨ms,bytes⟩ := pair
        exact payload_exact (tags_exact h).1 bytes

theorem canonical (bs : List Byte) (ws : List Word) :
    decode bs = some ws ↔ ws.length ≤ maxWords ∧ pack ws = bs := by
  rw [decode_exact,accepts_iff]

theorem failure (bs : List Byte) :
    decode bs = none ↔ ¬ ∃ ws, ws.length ≤ maxWords ∧ pack ws = bs := by
  constructor
  · rintro bad ⟨ws,ok⟩
    rw [(canonical _ _).mpr ok] at bad
    contradiction
  · intro bad
    cases e : decode bs with
    | none => rfl
    | some ws => exact False.elim (bad ⟨ws,(canonical _ _).mp e⟩)

theorem residual {bs : List Byte} {ws : List Word} (ok : decode bs = some ws)
    {more : List Byte} (ne : more ≠ []) : decode (bs ++ more) = none := by
  rw [decode_exact] at ok ⊢
  exact reject_trailing ok ne

theorem truncation {bs more : List Byte} {ws : List Word}
    (ok : decode (bs ++ more) = some ws) (ne : more ≠ []) : decode bs = none := by
  rw [decode_exact] at ok ⊢
  exact reject_truncated ok ne

/-- On a successful split the indexed loop and the specification agree on
every word stream, even one that does not come from an encoder. -/
theorem split_loop {n : Nat} {bs ts payloadBytes : List Byte}
    (ok : splitTags n bs = some (ts,payloadBytes)) :
    ∃ ms, readTags n bs = some (ms,payloadBytes) ∧ ms.length = n ∧
      tags ms = ts ∧ ∀ data, run ts 0 n [] data = readMany ms data := by
  rw [split_exact,Option.map_eq_some_iff] at ok
  obtain ⟨⟨ms,rest⟩,read,eq⟩ := ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have len := (tags_exact read).1
  exact ⟨ms,read,len,rfl,fun data => by rw [← len,groups]⟩

theorem success_iff {ms : List Mode} {data front tail : List Word} :
    run (tags ms) 0 ms.length [] data = some (front,tail) ↔
      front.length = 32*ms.length ∧ writeMany ms.length (front ++ tail) = (ms,data) := by
  rw [groups]
  refine ⟨many_exact,?_⟩
  rintro ⟨size,write⟩
  obtain ⟨_,_,read⟩ := many_roundtrip (xs := front ++ tail) (n := ms.length)
    (by rw [List.length_append,size]; omega)
  rw [write,← size,List.take_left,List.drop_left] at read
  exact read

/-- The tag subscript, shift and the upcoming 32-word append fit the selected
header. In particular the maximum loop trip count is 16,384. -/
theorem bounds {words i : Nat} {bs ts payloadBytes : List Byte}
    (cap : words ≤ maxWords) (ok : splitTags (words/32) bs = some (ts,payloadBytes))
    (inside : i < words/32) :
    words/32 ≤ 16384 ∧ ts.length ≤ 4096 ∧ i/4 < ts.length ∧
      2 * (i%4) < 8 ∧ 32*i+32 ≤ words := by
  obtain ⟨ms,_,len,rfl,_⟩ := split_loop ok
  rw [tag_count,len]
  unfold maxWords at cap
  omega

theorem step_size {ts : List Byte} {i : Nat} {out data next rest : List Word}
    (ok : GroupPilot.step ts i out data = some (next,rest)) :
    next.length = out.length + 32 := by
  rw [GroupPilot.step] at ok
  obtain ⟨b,_,h⟩ := Option.bind_eq_some_iff.mp ok
  rw [GroupPilot.from_tag,Option.map_eq_some_iff] at h
  obtain ⟨⟨g,_⟩,read,eq⟩ := h
  obtain ⟨rfl,_⟩ := Prod.mk.inj eq
  rw [List.length_append,(read_exact read).1]

theorem output_size {ts : List Byte} {i count : Nat} {out data front tail : List Word}
    (ok : run ts i count out data = some (front,tail)) :
    front.length = out.length + 32*count := by
  induction count generalizing i out data with
  | zero =>
    rw [run] at ok
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj ok)
    simp
  | succ n ih =>
    rw [run] at ok
    obtain ⟨⟨next,rest⟩,step,more⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih more,step_size step]
    omega

/-- A successful decode exposes the actual raw tag slice, every packed
word, the group output, and the residual data appended by the source. -/
theorem witness {bs : List Byte} {ws : List Word} (ok : decode bs = some ws) :
    ∃ size after ts bytes data front rest,
      readLe bs = some (size,after) ∧ size.toNat = 4 * ws.length ∧ ws.length ≤ maxWords ∧
      splitTags (ws.length/32) after = some (ts,bytes) ∧
      chunk bytes = (data,[]) ∧ data.length ≤ ws.length ∧
      run ts 0 (ws.length/32) [] data = some (front,rest) ∧
      front.length = 32*(ws.length/32) ∧ rest.length = ws.length%32 ∧ ws = front ++ rest := by
  unfold decode at ok
  obtain ⟨⟨size,after⟩,read,next⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at next
  split at next
  · contradiction
  rename_i fit
  obtain ⟨⟨ts,bytes⟩,tags,done⟩ := Option.bind_eq_some_iff.mp next
  unfold payload at done
  cases raw : chunk bytes with
  | mk data tail =>
    rw [raw] at done
    dsimp only at done
    split at done
    · contradiction
    rename_i fits
    have empty : tail = [] := by
      by_cases e : tail = []
      · exact e
      · exact False.elim (fits (.inl e))
    subst tail
    obtain ⟨⟨front,rest⟩,looped,last⟩ := Option.bind_eq_some_iff.mp done
    dsimp only at last
    split at last
    · contradiction
    rename_i residual
    have echo := (Option.some.inj last).symm
    have len := output_size looped
    rw [List.length_nil,Nat.zero_add] at len
    have same : ws.length = size.toNat/4 := by
      rw [echo,List.length_append,len]
      omega
    refine ⟨size,after,ts,bytes,data,front,rest,read,?_,?_,?_,raw,?_,?_,?_,?_,echo⟩
    · omega
    · omega
    · rwa [same]
    · omega
    · rwa [same]
    · rwa [same]
    · omega

#print axioms slot
#print axioms indexed
#print axioms loop
#print axioms groups
#print axioms rejected
#print axioms arbitrary_suffix
#print axioms split_exact
#print axioms chunk_exact
#print axioms payload_exact
#print axioms decode_exact
#print axioms canonical
#print axioms failure
#print axioms residual
#print axioms truncation
#print axioms split_loop
#print axioms success_iff
#print axioms bounds
#print axioms step_size
#print axioms output_size
#print axioms witness
end NC4.Sparse.ManyPilot
