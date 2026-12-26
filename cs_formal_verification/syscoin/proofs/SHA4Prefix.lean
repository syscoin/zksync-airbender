import SHA4Packed

/-! The 16-byte seed prefix and segmented SHA-256 suffix of the guest model. -/
namespace SHA4.Prefix
open Packed

abbrev Bytes := List B
abbrev Blocks := List Bytes

def Full (bs : Blocks) : Prop := ∀ b ∈ bs, b.length = 64

structure Stream where
  done : Blocks
  used : Bytes

structure Valid (bytes : Bytes) (s : Stream) : Prop where
  full : Full s.done
  room : s.used.length < 64
  contents : s.done.flatten ++ s.used = bytes

def fill (s : Stream) (p : Bytes) : Stream :=
  let joined := s.used ++ p
  if joined.length = 64 then ⟨s.done ++ [joined],[]⟩ else ⟨s.done,joined⟩

theorem fill_ok {s : Stream} {x : Bytes} (h : Valid x s) (p : Bytes)
    (size : s.used.length + p.length ≤ 64) : Valid (x ++ p) (fill s p) := by
  unfold fill
  dsimp only
  split
  · rename_i eq
    constructor
    · intro b hb
      simp only [List.mem_append,List.mem_singleton] at hb
      rcases hb with left|rfl
      · exact h.full _ left
      · exact eq
    · exact Nat.zero_lt_succ _
    · simp [← h.contents]
  · rename_i ne
    rw [List.length_append] at ne
    exact ⟨h.full,by simpa only [List.length_append] using Nat.lt_of_le_of_ne size ne,
      by simp [← h.contents]⟩

/-- A part is copied in runs of min(remaining, free) bytes. A full block is
    emitted immediately, so the carry into the next part is always short. -/
def absorb (s : Stream) (p : Bytes) : Stream :=
  if h : 0 < p.length ∧ s.used.length < 64 then
    let n := min p.length (64-s.used.length)
    absorb (fill s (p.take n)) (p.drop n)
  else s
termination_by p.length
decreasing_by
  simp only [List.length_drop]
  omega

theorem absorb_ok {s : Stream} {x : Bytes} (h : Valid x s) (p : Bytes) :
    Valid (x ++ p) (absorb s p) := by
  induction s,p using absorb.induct generalizing x with
  | case1 s p pos n ih =>
    have ok := fill_ok h (p.take n) (by rw [List.length_take]; unfold n; omega)
    have result := ih ok
    rw [List.append_assoc,List.take_append_drop] at result
    rw [absorb,dite_eq_left pos]
    exact result
  | case2 s p neg =>
    have room := h.room
    have empty := List.eq_nil_of_length_eq_zero (show p.length = 0 by omega)
    rw [absorb,dite_eq_right neg,empty,List.append_nil]
    exact h

theorem stream_ok {s : Stream} {x : Bytes} (h : Valid x s) (parts : List Bytes) :
    Valid (x ++ parts.flatten) (parts.foldl absorb s) := by
  induction parts generalizing s x with
  | nil => simpa using h
  | cons a rest ih =>
    rw [List.flatten_cons,← List.append_assoc,List.foldl_cons]
    exact ih (absorb_ok h a)

/-- The short branch concatenates without compressing. The long branch streams
    through complete blocks while retaining only the partial final block. -/
def start (parts : List Bytes) : Stream :=
  if parts.flatten.length ≤ 55 then ⟨[],parts.flatten⟩ else parts.foldl absorb ⟨[],[]⟩

theorem start_ok (parts : List Bytes) : Valid parts.flatten (start parts) := by
  unfold start
  split
  · exact ⟨by simp [Full],by dsimp only; omega,rfl⟩
  · have empty : Valid [] ⟨[],[]⟩ := ⟨by simp [Full],by decide,rfl⟩
    simpa using stream_ok empty parts

theorem blocks_length {bs : Blocks} (ok : Full bs) :
    bs.flatten.length = bs.length * 64 := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    have h := ok x (by simp)
    have t : Full xs := fun z hz => ok z (List.mem_cons_of_mem _ hz)
    rw [List.flatten_cons,List.length_append,List.length_cons,h,ih t]
    omega

theorem tail_size {s : Stream} {x : Bytes} (ok : Valid x s) :
    x.length % 64 = s.used.length := by
  rw [← ok.contents,List.length_append,blocks_length ok.full]
  have room := ok.room
  omega

def field64 (n : Nat) : Bytes :=
  List.ofFn fun i : Fin 8 => atBE (w := 8) (n := 8) (BitVec.ofNat 64 (8*n)) i.val

theorem field64_length (n : Nat) : (field64 n).length = 8 := by simp [field64]

def assemble (bs : Bytes) (n : Nat) := joinBE (fun i => bs[i]?.getD (0:B)) n

theorem field64_exact (n : Nat) (h : 8*n < 2^64) :
    (assemble (field64 n) 8).toNat = 8*n := by
  have e : assemble (field64 n) 8 = BitVec.ofNat 64 (8*n) := by
    apply at_inj (w := 8) (n := 8)
    intro i hi
    rw [assemble,join_at _ hi,List.getElem?_eq_getElem (by rwa [field64_length])]
    simp only [field64,List.getElem_ofFn,Option.getD_some]
  rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

def zeros (n : Nat) : Nat := (119 - n%64) % 64

def pad (msg : Bytes) : Bytes :=
  msg ++ [0x80] ++ List.replicate (zeros msg.length) 0 ++ field64 msg.length

theorem pad_aligned (msg : Bytes) :
    (pad msg).length % 64 = 0 ∧ zeros msg.length < 64 ∧
      (8*msg.length+1+(7+8*zeros msg.length)) % 512 = 448 := by
  simp only [pad,List.length_append,List.length_singleton,List.length_replicate,
    field64_length,zeros]
  omega

/-- When the residual byte count is at least 56, the length belongs to a
    fresh block. In either branch n includes the entire 64-byte prefix. -/
def finish (p : Bytes) (n : Nat) : Blocks :=
  if p.length ≥ 56 then
    [p ++ [0x80] ++ List.replicate (63-p.length) 0,
      List.replicate 56 0 ++ field64 n]
  else
    [p ++ [0x80] ++ List.replicate (55-p.length) 0 ++ field64 n]

theorem finish_ok (p : Bytes) (n : Nat) (size : n%64 = p.length) :
    Full (finish p n) ∧ (finish p n).flatten =
      p ++ [0x80] ++ List.replicate (zeros n) 0 ++ field64 n := by
  have lim : p.length < 64 := by omega
  unfold finish
  split
  · have eq : zeros n = 63 - p.length + 56 := by unfold zeros; omega
    constructor
    · simp only [Full,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
        List.length_append,List.length_singleton,List.length_replicate,field64_length,and_true]
      omega
    · rw [eq,List.replicate_add]
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  · have eq : zeros n = 55 - p.length := by unfold zeros; omega
    constructor
    · simp only [Full,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
        List.length_append,List.length_singleton,List.length_replicate,field64_length,and_true]
      omega
    · rw [eq]
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil]

abbrev Seed := Fin 16 → B

def seedBlock (seed : Seed) : Bytes := List.ofFn seed ++ List.replicate 48 0

theorem prefix_length (seed : Seed) : (seedBlock seed).length = 64 := by simp [seedBlock]

def chunks (seed : Seed) (parts : List Bytes) : Blocks :=
  let s := start parts
  seedBlock seed :: (s.done ++ finish s.used (64+parts.flatten.length))

/-- Segments may have arbitrary lengths, including zero and exact multiples
    of 64. No segment boundary inserts a padding byte. -/
theorem chunks_spec (seed : Seed) (parts : List Bytes) :
    Full (chunks seed parts) ∧
    (chunks seed parts).flatten = pad (seedBlock seed ++ parts.flatten) := by
  have ok := start_ok parts
  obtain ⟨complete,body⟩ := finish_ok (start parts).used (64+parts.flatten.length)
    (by rw [← tail_size ok]; omega)
  constructor
  · rw [chunks,Full,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨prefix_length _,ok.full,complete⟩
  · unfold chunks pad
    dsimp only
    rw [List.length_append,prefix_length,List.flatten_cons,List.flatten_append,body]
    simp only [List.append_assoc]
    rw [← List.append_assoc (start parts).done.flatten,ok.contents]

theorem chunks_unique {xs ys : Blocks} (hx : Full xs) (hy : Full ys)
    (h : xs.flatten = ys.flatten) : xs = ys := by
  have len : xs.length = ys.length := by
    have a := congrArg List.length h
    rw [blocks_length hx,blocks_length hy] at a
    omega
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      rw [List.flatten_cons,List.flatten_cons] at h
      obtain ⟨e,t⟩ := List.append_inj h ((hx _ (by simp)).trans (hy _ (by simp)).symm)
      rw [e,ih (fun _ ok => hx _ (List.mem_cons_of_mem _ ok))
        (fun _ ok => hy _ (List.mem_cons_of_mem _ ok)) t (Nat.succ.inj len)]

def block (b : Bytes) : Message := assemble b 64

theorem block_exact (b : Bytes) (h : b.length = 64) : List.ofFn (raw (block b)) = b := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  rw [List.getElem_ofFn]
  change atBE (w := 8) (n := 64) (joinBE (fun j => b[j]?.getD (0:B)) 64) i = b[i]
  rw [join_at _ (by omega : i < 64),List.getElem?_eq_getElem hj,Option.getD_some]

def iv : Digest :=
  0x6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19

theorem iv_words : deserialize iv =
    ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
     0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩ := by
  rfl

abbrev Output := BitVec 128

/-- The first N/4 complete words, each big-endian, with N = 16. -/
def takeWords (d : Digest) : Output :=
  joinBE (fun i => Caller.stateWord (deserialize d) ⟨i%8,by omega⟩) 4

theorem takeWords_exact (d : Digest) : takeWords d = d.extractLsb' 128 128 := by
  apply at_inj (w := 32) (n := 4)
  intro i hi
  rw [takeWords,join_at _ hi,deserialize,Caller.stateWord_of]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [atBE,BitVec.getLsbD_extractLsb',decide_eq_true hj,Bool.true_and,
    Nat.mod_eq_of_lt (by omega : i < 8)]
  rw [decide_eq_true (by omega),Bool.true_and]
  congr 1
  omega

abbrev Step := Digest → Message → Digest → Prop

def Chain (step : Step) : Blocks → Digest → Digest → Prop
  | [], d, out => out = d
  | first :: rest, d, out => ∃ mid, step d (block first) mid ∧ Chain step rest mid out

def accumulate (d : Digest) (b : Bytes) : Digest := digest d (block b)

theorem chain_iff {step : Step} (law : ∀ d b x, step d b x ↔ x = digest d b)
    (bs : Blocks) (d out : Digest) :
    Chain step bs d out ↔ out = bs.foldl accumulate d := by
  induction bs generalizing d with
  | nil => rfl
  | cons b rest ih =>
    rw [Chain,List.foldl_cons]
    simp only [law,ih,exists_eq_left,accumulate]

/-- Byte-aligned messages only, with the standard 64-bit length limit.
    The complete-block partition is required independently of the stream. -/
def Hash (msg : Bytes) (full : Digest) : Prop :=
  8*msg.length < 2^64 ∧ ∃ bs, Full bs ∧ bs.flatten = pad msg ∧ Chain Fips bs iv full

def rest (parts : List Bytes) : Blocks :=
  let s := start parts
  s.done ++ finish s.used (64+parts.flatten.length)

def Cached (seed : Seed) (mid : Digest) := Admitted iv (block (seedBlock seed)) mid

def Suffix (mid : Digest) (parts : List Bytes) (out : Output) : Prop :=
  ∃ full, Chain Admitted (rest parts) mid full ∧ out = takeWords full

theorem admitted_iff (d : Digest) (b : Message) (out : Digest) :
    Admitted d b out ↔ out = digest d b := (worker_fips d b out).trans (fips_iff d b out)

theorem cache_iff (seed : Seed) (mid : Digest) :
    Cached seed mid ↔ mid = accumulate iv (seedBlock seed) := admitted_iff _ _ _

theorem hash_iff (seed : Seed) (parts : List Bytes) (d : Digest)
    (length : 8*(64+parts.flatten.length) < 2^64) :
    Hash (seedBlock seed ++ parts.flatten) d ↔ d = (chunks seed parts).foldl accumulate iv := by
  obtain ⟨h,eq⟩ := chunks_spec seed parts
  constructor
  · rintro ⟨_,bs,full,he,hc⟩
    rw [chunks_unique full h (he.trans eq.symm)] at hc
    exact (chain_iff fips_iff _ _ _).mp hc
  · intro hd
    exact ⟨by rwa [List.length_append,prefix_length],_,h,eq,(chain_iff fips_iff _ _ _).mpr hd⟩

/-- Any cached result from a legal seed call can be reused for any suffix
    split into any number of parts. The returned bytes are exactly the top
    128 bits of the independently padded, untruncated SHA-256 digest. -/
theorem cached_hash {seed : Seed} {mid : Digest} (ok : Cached seed mid)
    (adrs : Bytes) (parts : List Bytes) (out : Output)
    (length : 8*(64+(adrs ++ parts.flatten).length) < 2^64) :
    Suffix mid (adrs :: parts) out ↔
    ∃ d, Hash (seedBlock seed ++ (adrs ++ parts.flatten)) d ∧ out = d.extractLsb' 128 128 := by
  have ready := (cache_iff _ _).mp ok
  have law := hash_iff seed (adrs :: parts)
  simp only [List.flatten_cons] at law
  rw [ready,Suffix]
  simp only [chain_iff admitted_iff,law _ length,takeWords_exact,chunks,List.foldl_cons,rest]

theorem one_output (mid : Digest) (parts : List Bytes) : ∃! out, Suffix mid parts out := by
  simp only [Suffix,chain_iff admitted_iff,exists_eq_left]
  exact ⟨_,rfl,fun _ he => he⟩

theorem split_invariant {seed : Seed} {mid : Digest} (ok : Cached seed mid)
    (a a' : Bytes) (p q : List Bytes) (eq : a ++ p.flatten = a' ++ q.flatten)
    (length : 8*(64+(a ++ p.flatten).length) < 2^64) (out : Output) :
    Suffix mid (a :: p) out ↔ Suffix mid (a' :: q) out := by
  rw [cached_hash ok _ _ _ length,cached_hash ok _ _ _ (by rwa [← eq]),eq]

/-- The guest uses usize for the suffix and the addition of its 64-byte
    prefix. Bounding the total also bounds every partial sum. -/
theorem rv32_call (seed : Seed) (adrs : Bytes) (parts : List Bytes)
    (fits : 64 + (adrs ++ parts.flatten).length < 2^32) :
    ∃! out : Output, (∃ mid, Cached seed mid ∧ Suffix mid (adrs :: parts) out) ∧
      ∃ d, Hash (seedBlock seed ++ (adrs ++ parts.flatten)) d ∧ out = d.extractLsb' 128 128 := by
  let m := accumulate iv (seedBlock seed)
  have ok : Cached seed m := (cache_iff _ _).mpr rfl
  obtain ⟨x,hx,unique⟩ := one_output m (adrs :: parts)
  refine ⟨x,⟨⟨m,ok,hx⟩,(cached_hash ok adrs parts x (by omega)).mp hx⟩,?_⟩
  rintro out ⟨⟨mid,hmid,ht⟩,_⟩
  have same : mid = m := (cache_iff _ _).mp hmid
  rw [same] at ht
  exact unique out ht

#print axioms rv32_call
#print axioms absorb_ok
#print axioms stream_ok
#print axioms field64_exact
#print axioms pad_aligned
#print axioms finish_ok
#print axioms chunks_spec
#print axioms chunks_unique
#print axioms block_exact
#print axioms iv_words
#print axioms takeWords_exact
#print axioms hash_iff
#print axioms cached_hash
#print axioms one_output
#print axioms split_invariant

end SHA4.Prefix
