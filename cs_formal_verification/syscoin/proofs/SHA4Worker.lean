import SHA4Field

/-! Active four-round word/RAM relation for Airbender 06ce4450, decoded
    at exact field equalities and fixed byte table membership. -/
namespace SHA4.Worker

open Syscoin.SHA256Group4.E39610A6
open SHA4.Field Carried Caller Selected
abbrev Fp := Syscoin.BabyBear6.E39610A6.F

def Add (xs : List W) (z : W) : Prop :=
  ∃ c d : Fp, Table (· &&& ·) c 7 c ∧ Table (· &&& ·) d 7 d ∧
    (xs.map fst16).sum - fst16 z - 65536*c = 0 ∧
    (xs.map snd16).sum + c - snd16 z - 65536*d = 0

theorem and_seven (c : Fp) :
    Table (· &&& ·) c 7 c ↔ ∃ n, Carry.lookup n ∧ c = (n : Fp) := by
  have seven : (7:Fp) = Field.f (7#8) := by simp [Field.f]
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := (table_inputs h).1
    rw [seven, table_iff, f_inj] at h
    exact ⟨a.toNat, ⟨a.isLt, by simpa using congrArg BitVec.toNat h.symm⟩, rfl⟩
  · rintro ⟨n,hn,rfl⟩
    have h : (n:Fp) = Field.f (BitVec.ofNat 8 n) := by
      rw [Field.f, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn.1]
    rw [h, seven, table_iff, f_inj]
    apply BitVec.eq_of_toNat_eq
    simpa only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn.1,
      show 7 % 2^8 = 7 by decide] using hn.2.symm

private theorem sums (xs : List W) :
    (xs.map fst16).sum = (Carry.low (xs.map limbs) : Fp) ∧
    (xs.map snd16).sum = (Carry.high (xs.map limbs) : Fp) := by
  induction xs with
  | nil => simp [Carry.low, Carry.high]
  | cons w xs ih =>
    simp only [Carry.low, Carry.high, List.map_cons, List.sum_cons, Nat.cast_add,
      fst16, snd16] at *
    exact ⟨congrArg (_ + ·) ih.1,congrArg (_ + ·) ih.2⟩

private theorem residue (x y c : Nat) :
    (x:Fp) - (y:Fp) - 65536*(c:Fp) = 0 ↔ x % Carry.p = (y + 65536*c) % Carry.p := by
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm, ← Nat.cast_ofNat (n := 65536),
    ← Nat.cast_mul, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  rfl

theorem add_iff (xs : List W) (z : W) : Add xs z ↔ SumRow xs z := by
  unfold Add
  simp only [and_seven, (sums xs).1, (sums xs).2, fst16, snd16]
  constructor
  · rintro ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,l,h⟩
    rw [← Nat.cast_add] at h
    exact ⟨(a,b),split_valid z,ha,hb,(residue _ _ _).mp l,(residue _ _ _).mp h⟩
  · rintro ⟨⟨a,b⟩,_,ha,hb,l,h⟩
    exact ⟨(a:Fp),(b:Fp),⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,(residue _ _ _).mpr l,
      by rw [← Nat.cast_add]; exact (residue _ _ _).mpr h⟩

/-- Inputs in Rust order w[i-16], w[i-15], w[i-7], w[i-2]. -/
def Expand (a b c d z : W) : Prop :=
  ∃ x y u v, (Read4 b x ∧ SigmaRaw x 7 18 3 true u) ∧
    (Read4 d y ∧ SigmaRaw y 17 19 10 true v) ∧ Add [a,u,c,v] z

private theorem canonical_exact (x : W) : exact4 x (canonical x) := fun _ _ => rfl

theorem expand_iff (a b c d z : W) : Expand a b c d z ↔ z = appendWord a b c d := by
  simp only [Expand, sigma_raw_iff, add_iff, appendWord]
  have law (u v : W) : SumRow [a,u,c,v] z ↔ z = a + u + c + v := by
    rw [sum_iff [a,u,c,v] z (show 2 ≤ 4 by decide) (show 4 ≤ 5 by decide)]
    have z0 (x:W) : x + 0 = x := BitVec.add_zero x
    simp only [List.sum_cons,List.sum_nil,z0,BitVec.add_assoc]
  simp only [law]
  constructor
  · rintro ⟨_,_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,h⟩
    exact h
  · intro h
    exact ⟨_,_,_,_,⟨canonical_exact b,rfl⟩,⟨canonical_exact d,rfl⟩,h⟩

/-- The e and a wires in the two big sigmas are reused for CH and MAJ. -/
def Stage (s : State) (k w : W) (next : State) : Prop :=
  ∃ aa bb cc ee ff gg sa se ch maj,
    (Read4 s.a aa ∧ SigmaRaw aa 2 13 22 false sa) ∧
    (Read4 s.e ee ∧ SigmaRaw ee 6 11 25 false se) ∧
    (Read4 s.e ee ∧ Read4 s.f ff ∧ Read4 s.g gg ∧ Ternary Choice ee ff gg ch) ∧
    (Read4 s.a aa ∧ Read4 s.b bb ∧ Read4 s.c cc ∧ Ternary Majority aa bb cc maj) ∧
    ∃ t a e, Add [s.h,se,ch,k,w] t ∧ Add [t,sa,maj] a ∧ Add [s.d,t] e ∧
    next = ⟨a,s.a,s.b,s.c,e,s.e,s.f,s.g⟩

theorem stage_iff (s : State) (k w : W) (next : State) :
    Stage s k w next ↔ next = step s k w := by
  cases s
  have z0 (x:W) : x + 0 = x := BitVec.add_zero x
  simp (disch := simp only [List.length_cons, List.length_nil]; decide) only
    [Stage,sigma_raw_iff,choice_iff,majority_iff,add_iff,sum_iff,
      List.sum_cons,List.sum_nil,z0,BitVec.add_assoc,step]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,_,_,rfl⟩,⟨_,_,_,rfl⟩,
      _,_,_,rfl,rfl,rfl,h⟩
    simpa only [BitVec.add_assoc] using h
  · intro h
    refine ⟨_,_,_,_,_,_,_,_,_,_,⟨canonical_exact _,rfl⟩,⟨canonical_exact _,rfl⟩,
      ⟨canonical_exact _,canonical_exact _,canonical_exact _,rfl⟩,
      ⟨canonical_exact _,canonical_exact _,canonical_exact _,rfl⟩,_,_,_,rfl,rfl,rfl,?_⟩
    simpa only [BitVec.add_assoc] using h

/-- The schedule is extended before the four state updates. Only the
    original first four words go to the updates. -/
def Unrolled (sel : Nat → Bool) (x y : Pair) : Prop :=
  let s := x.1
  let w := x.2
  ∃ u v r q s1 s2 s3 s4,
    Expand (w 0) (w 1) (w 9) (w 14) u ∧
    Expand (w 1) (w 2) (w 10) (w 15) v ∧
    Expand (w 2) (w 3) (w 11) u r ∧
    Expand (w 3) (w 4) (w 12) v q ∧
    Stage s  (rowWord sel 0) (w 0) s1 ∧
    Stage s1 (rowWord sel 1) (w 1) s2 ∧
    Stage s2 (rowWord sel 2) (w 2) s3 ∧
    Stage s3 (rowWord sel 3) (w 3) s4 ∧
    y = (s4,fun j => if h : j.val + 4 < 16 then w ⟨j.val+4,h⟩ else
      if j.val = 12 then u else if j.val = 13 then v else if j.val = 14 then r else q)

theorem unrolled_iff (sel : Nat → Bool) (x y : Pair) :
    Unrolled sel x y ↔ Four sel x y := by
  cases x
  simp only [Unrolled,expand_iff,stage_iff,four_iff,rowStep,appendFour]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

def WriteEq (active : Fp) (expected out : W) : Prop :=
  active*fst16 expected - fst16 out = 0 ∧ active*snd16 expected - snd16 out = 0

theorem write_active (expected out : W) :
    WriteEq 1 expected out ↔ expected = out := by
  rw [WriteEq,one_mul,one_mul,sub_eq_zero,sub_eq_zero,rebuild]

theorem write_padding (expected out : W) :
    WriteEq 0 expected out ↔ out = 0 := by
  have l : fst16 0 = 0 := by simp [fst16,limbs]
  have h : snd16 0 = 0 := by simp [snd16,limbs]
  rw [WriteEq,zero_mul,zero_mul,sub_eq_zero,sub_eq_zero,← rebuild,l,h]
  simp only [eq_comm]

/-- Writes are fields for the two canonical limbs of each of 24 RAM words. -/
def Active (sel : Nat → Bool) (reads writes : Words) : Prop :=
  ∃ y, Unrolled sel (decode reads) y ∧ ∀ i, WriteEq 1 (encode y i) (writes i)

theorem active_iff (sel : Nat → Bool) (reads writes : Words) :
    Active sel reads writes ↔ Four sel (decode reads) (decode writes) := by
  simp only [Active,unrolled_iff,write_active]
  constructor
  · rintro ⟨y,rows,h⟩
    rw [← show encode y = writes from funext h,read_back]
    exact rows
  · intro rows
    exact ⟨_,rows,congrFun (write_back writes)⟩

/-- The term of weight zero in the index constraint contributes zero. -/
def sumBits (sel : Nat → Bool) (coeff : Nat → Nat) : Nat → Fp
  | 0 => 0
  | n+1 => sumBits sel coeff n + (coeff n : Fp) * (if sel n then 1 else 0)

theorem sum_bits_cast (sel : Nat → Bool) (coeff : Nat → Nat) (n : Nat) :
    sumBits sel coeff n = (weighted sel coeff n : Fp) := by
  induction n with
  | zero => simp [sumBits,weighted]
  | succ n ih =>
    cases h : sel n <;> simp [sumBits,weighted,ih,h]

def Select (sel : Nat → Bool) (lo hi : Nat) : Prop :=
  lo < 65536 ∧ hi < 65536 ∧ (hi:Fp) = 0 ∧
  sumBits sel ones 16 - 1 = 0 ∧ sumBits sel id 16 - (lo:Fp) = 0

theorem select_iff (sel : Nat → Bool) (lo hi : Nat) : Select sel lo hi ↔ Row sel lo hi := by
  have zero (n : Nat) : (n:Fp) = 0 ↔ n % p = 0 := by
    rw [← Nat.cast_zero (R := Fp), ZMod.natCast_eq_natCast_iff',Nat.zero_mod]
    rfl
  have one (n : Nat) : (n:Fp) = 1 ↔ n % p = 1 := by
    rw [← Nat.cast_one (R := Fp), ZMod.natCast_eq_natCast_iff']
    rfl
  rw [Select,zero _,sum_bits_cast,sum_bits_cast,sub_eq_zero,one _,sub_eq_zero,
    ZMod.natCast_eq_natCast_iff']
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
         fun h => ⟨h.lowRange,h.highRange,h.highZero,h.count,h.index⟩⟩

theorem constants_enter {sel : Nat → Bool} {lo hi : Nat}
    (h : Select sel lo hi) (j : Fin 4) :
    fst16 (rowWord sel j) = sumBits sel (fun g => limb g j.val 0) 16 ∧
    snd16 (rowWord sel j) = sumBits sel (fun g => limb g j.val 1) 16 := by
  have hr := (select_iff _ _ _).mp h
  have same (x : Nat) : ((x % p : Nat) : Fp) = (x:Fp) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact Nat.mod_mod _ _
  simp only [fst16,snd16,selector_limbs hr,rowLimb,sum_bits_cast,same,and_self]

def Trace (m : Window) (iv : State) (t : Path) : Prop :=
  t 0 = (iv,m) ∧ ∀ g : Fin 16, ∃ sel lo hi, Select sel lo hi ∧ lo + 65536*hi = g.val ∧
    Active sel (encode (t g.castSucc)) (encode (t g.succ))

theorem trace_iff (m : Window) (iv : State) (t : Path) :
    Trace m iv t ↔ Carried.Trace m iv t := by
  simp only [Trace,Carried.Trace,select_iff,active_iff,read_back]

theorem unique (m : Window) (iv : State) (t : Path) : Trace m iv t ↔ t = expected m iv :=
  (trace_iff _ _ _).trans (Carried.unique _ _ _)

theorem result {m : Window} {iv : State} {t : Path} (h : Trace m iv t) :
    (feed iv (t 16).1, (t 16).2) =
    (compress constants m iv, fun i => expanded m (64+i.val)) :=
  trace_result ((trace_iff _ _ _).mp h)

variable {p : Layout} {rom ram a : Nat}

/-- This is the actual old/new word order from the modeled destructive
    replay. No freedom to substitute another successor. -/
theorem replay (v : Valid p rom ram) (r : RAM) (tick : Nat) (g : Fin 16)
    {sel : Nat → Bool} {lo hi : Nat} (hr : Select sel lo hi) (hid : lo + 65536*hi = g.val)
    (writes : Words) :
    Active sel (fun j => (replaySlot p g.val tick r j).old) writes ↔
    writes = fun j => (replaySlot p g.val tick r j).new := by
  have good := replay_rows v r tick g ((select_iff _ _ _).mp hr) hid
  rw [active_iff,four_iff]
  change decode writes = rowStep sel (inputs p g.val tick r) ↔ _
  rw [← (four_iff _ _ _).mp good]
  constructor
  · intro h
    have eq := congrArg encode h
    rw [write_back,write_back] at eq
    exact eq
  · intro h
    exact congrArg decode h

theorem caller_unique (v : Valid p rom ram) (sep : Separate p a) (raw : Block) (r : RAM)
    (stamp : Nat) (tick : Clock) (t : Path) :
    Trace (parse raw) (original a r) t ↔ t = observed p (prepare p a raw r stamp) tick := by
  obtain ⟨ready,kept⟩ := prepare_ok v sep raw r stamp
  have h := Carried.caller_trace v ready tick
  rw [kept] at h
  rw [unique, (Carried.unique _ _ _).mp h]

/-- Every read/write path at the word interface is uniquely determined,
    and the modeled guest feed-forward gives the scalar compression. -/
theorem compression (v : Valid p rom ram) (sep : Separate p a) (raw : Block) (r : RAM)
    (stamp : Nat) (tick : Clock) :
    let m := parse raw
    let iv := original a r
    let path := observed p (prepare p a raw r stamp) tick
    (∀ t, Trace m iv t ↔ t = path) ∧
    (feed iv (path 16).1, (path 16).2) =
      (compress constants m iv, fun i => expanded m (64+i.val)) ∧
    caller p a raw r stamp tick = feed iv (path 16).1 := by
  have hx := caller_unique v sep raw r stamp tick
  have eq := result ((hx _).mpr rfl)
  exact ⟨hx,eq,(caller_correct v sep raw r stamp tick).trans (congrArg Prod.fst eq).symm⟩

#print axioms and_seven
#print axioms add_iff
#print axioms expand_iff
#print axioms stage_iff
#print axioms unrolled_iff
#print axioms write_padding
#print axioms active_iff
#print axioms select_iff
#print axioms constants_enter
#print axioms unique
#print axioms replay
#print axioms caller_unique
#print axioms compression

end SHA4.Worker
