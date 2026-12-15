import SHA4Worker

/-! Independent big-endian bitstring interface to the SHA-256 worker model. -/
namespace SHA4.Packed
open Caller Selected

abbrev Message := BitVec 512
abbrev Digest := BitVec 256

/-- MSB-first concatenation of n words. -/
def joinBE (x : Nat → BitVec w) : (n : Nat) → BitVec (w*n)
  | 0 => 0
  | n+1 => joinBE x n ++ x n

def atBE (x : BitVec (w*n)) (i : Nat) := x.extractLsb' ((n-1-i)*w) w

theorem join_at (x : Nat → BitVec w) {i n : Nat} (hi : i < n) :
    atBE (joinBE x n) i = x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [atBE,joinBE,BitVec.getLsbD_extractLsb',decide_eq_true hj,
      Bool.true_and,BitVec.getLsbD_append,Nat.succ_sub_one]
    by_cases h : i = n
    · subst i
      simp [hj]
    · have hlt : i < n := by omega
      have e : n-i = n-1-i+1 := by omega
      rw [e,Nat.succ_mul,ite_eq_right (by omega)]
      rw [show (n-1-i)*w+w+j-w = (n-1-i)*w+j by omega]
      have eq := congrArg (fun b : BitVec w => b.getLsbD j) (ih hlt)
      simpa only [atBE,BitVec.getLsbD_extractLsb',decide_eq_true hj,Bool.true_and] using eq

theorem at_inj {x y : BitVec (w*n)} (h : ∀ i, i < n → atBE x i = atBE y i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hw : 0 < w := by
    by_contra!
    simp [show w = 0 by omega] at hj
  have hq : j/w < n := by
    rw [Nat.div_lt_iff_lt_mul hw,Nat.mul_comm]
    exact hj
  have hr := Nat.mod_lt j hw
  have rev (q : Nat) (hq : q < n) : n-1-q < n ∧ n-1-(n-1-q) = q := by omega
  have eq := congrArg (fun b : BitVec w => b.getLsbD (j%w)) (h (n-1-j/w) (rev _ hq).1)
  have pos : (n-1-(n-1-j/w))*w + j%w = j := by
    rw [(rev _ hq).2, Nat.mul_comm, Nat.div_add_mod]
  simpa only [atBE,BitVec.getLsbD_extractLsb',decide_eq_true hr,Bool.true_and,pos] using eq

theorem at_join (x : BitVec (w*n)) : joinBE (atBE x) n = x :=
  at_inj fun _ hi => join_at _ hi

def raw (b : Message) : Block := fun i => atBE (w := 8) (n := 64) b i.val
def words (b : Message) : Window := fun i => atBE (w := 32) (n := 16) b i.val

theorem parse_words (b : Message) : parse (raw b) = words b := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [parse,raw,words,atBE,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
    decide_eq_true hj,Bool.true_and]
  repeat' split
  all_goals
    rw [decide_eq_true (by omega),Bool.true_and]
    congr 1
    omega

def serialize (s : State) : Digest :=
  joinBE (fun i => stateWord s ⟨i%8,by omega⟩) 8

def deserialize (d : Digest) : State :=
  stateFrom fun i => atBE (w := 32) (n := 8) d i.val

theorem serial_word (s : State) (i : Nat) (hi : i < 8) :
    atBE (w := 32) (n := 8) (serialize s) i = stateWord s ⟨i,hi⟩ := by
  rw [serialize,join_at _ hi]
  exact congrArg (stateWord s) (Fin.ext (Nat.mod_eq_of_lt hi))

theorem deserialize_serialize (s : State) : deserialize (serialize s) = s := by
  unfold deserialize
  have h : (fun i : Fin 8 => atBE (w := 32) (n := 8) (serialize s) i.val) = stateWord s :=
    funext fun i => serial_word s i i.isLt
  rw [h]
  rfl

theorem serialize_deserialize (d : Digest) : serialize (deserialize d) = d := by
  apply at_inj (w := 32) (n := 8)
  intro i hi
  rw [serial_word _ _ hi,deserialize,stateWord_of]

def rotr (x : W) (r : Nat) := (x >>> r) ||| (x <<< (32-r))

private theorem rot (x : W) (r : Nat) (hr : r < 32) : rotr x r = x.rotateRight r := by
  rw [rotr,BitVec.rotateRight_def,Nat.mod_eq_of_lt hr]

/-- The independent specification never reads W[64] or beyond. -/
structure Schedule (b : Message) (w : Nat → W) : Prop where
  input : ∀ i : Fin 16, w i.val = atBE (w := 32) (n := 16) b i.val
  extend : ∀ i, 16 ≤ i → i < 64 →
    let x := w (i-2)
    let y := w (i-15)
    w i = (rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)) + w (i-7) +
      (rotr y 7 ^^^ rotr y 18 ^^^ (y >>> 3)) + w (i-16)

theorem has_schedule (b : Message) : Schedule b (expanded (words b)) := by
  constructor
  · intro i
    rw [expanded,dite_eq_left i.isLt]
    rfl
  · intro i hi _
    dsimp only
    conv => lhs; rw [expanded,dite_eq_right (by omega)]
    simp (disch := decide) only [rot,small0,small1]

theorem fixes_schedule {b : Message} {w : Nat → W} (h : Schedule b w)
    (i : Nat) (hi : i < 64) : w i = expanded (words b) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases low : i < 16
    · exact (h.input ⟨i,low⟩).trans ((has_schedule b).input ⟨i,low⟩).symm
    · have high : 16 ≤ i := by omega
      rw [h.extend i high hi,(has_schedule b).extend i high hi]
      simp only [ih (i-2) (by omega) (by omega), ih (i-7) (by omega) (by omega),
        ih (i-15) (by omega) (by omega), ih (i-16) (by omega) (by omega)]

abbrev Registers := Fin 8 → W

def update (v : Registers) (k w : W) : Registers :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let f := v 5
  let g := v 6
  let h := v 7
  let t1 := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) +
     ((e &&& f) ^^^ (~~~e &&& g)) + k + w
  let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) +
     ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  fun i => match i.val with
    | 0 => t1 + t2 | 1 => a | 2 => b | 3 => c
    | 4 => d + t1 | 5 => e | 6 => f | _ => g

theorem update_state (s : State) (k w : W) :
    update (stateWord s) k w = stateWord (scalar s k w) := by
  cases s
  simp (disch := decide) only [update,scalar,rot]
  rfl

def constantAt (i : Nat) : W := if h : i < 64 then SHA4.table.get ⟨i,h⟩ else 0

private theorem constantAt_eq (i : Nat) (hi : i < 64) : constantAt i = constants i := by
  rw [constantAt,dite_eq_left hi,constants]
  exact congrArg SHA4.table.get (Fin.ext (Nat.mod_eq_of_lt hi).symm)

def run (w : Nat → W) (d : Digest) (n : Nat) : Registers :=
  (List.range n).foldl (fun v i => update v (constantAt i) (w i))
    (fun j => atBE (w := 32) (n := 8) d j.val)

theorem rounds {b : Message} {w : Nat → W} (h : Schedule b w)
    (d : Digest) (n : Nat) (hn : n ≤ 64) :
    run w d n = stateWord (reference constants (words b) (deserialize d) n) := by
  induction n with
  | zero =>
    funext i
    simp only [run,List.range_zero,List.foldl_nil,reference,deserialize,stateWord_of]
  | succ n ih =>
    have hi : n < 64 := by omega
    unfold run
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change update (run w d n) (constantAt n) (w n) = _
    rw [ih (by omega),constantAt_eq n hi,fixes_schedule h n hi,update_state,reference]

/-- Eight independent modular additions, in hash-word order. -/
def addBack (d : Digest) (v : Registers) : Digest :=
  joinBE (fun i => atBE (w := 32) (n := 8) d (i%8) + v ⟨i%8, by omega⟩) 8

private theorem feed_word (x y : State) (i : Fin 8) :
    stateWord (feed x y) i = stateWord x i + stateWord y i := by
  obtain ⟨i,hi⟩ := i
  iterate 8
    cases i
    case zero => rfl
    rename_i i
  omega

theorem addBack_eq (d : Digest) (s : State) :
    addBack d (stateWord s) = serialize (feed (deserialize d) s) := by
  apply at_inj (w := 32) (n := 8)
  intro i hi
  rw [addBack,join_at _ hi,serial_word _ _ hi,feed_word,deserialize,stateWord_of]
  have same : (⟨i%8,by omega⟩ : Fin 8) = ⟨i,hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [same,Nat.mod_eq_of_lt hi]

/-- Big-endian input, 64 schedule words, 64 updates, one final feed-forward.
    The specification uses only fixed-width shifts, Boolean operators and sums. -/
def Fips (d : Digest) (b : Message) (out : Digest) : Prop :=
  ∃ w, Schedule b w ∧ out = addBack d (run w d 64)

def digest (d : Digest) (b : Message) : Digest :=
  serialize (compress constants (words b) (deserialize d))

theorem fips_iff (d : Digest) (b : Message) (out : Digest) :
    Fips d b out ↔ out = digest d b := by
  have h (w : Nat → W) (ok : Schedule b w) : addBack d (run w d 64) = digest d b := by
    rw [rounds ok d _ (by decide),addBack_eq]
    rfl
  constructor
  · rintro ⟨w,ok,rfl⟩
    exact h w ok
  · rintro rfl
    exact ⟨_,has_schedule b,(h _ (has_schedule b)).symm⟩

def Admitted (d : Digest) (b : Message) (out : Digest) : Prop :=
  ∃ t, Worker.Trace (parse (raw b)) (deserialize d) t ∧
    out = serialize (feed (deserialize d) (t 16).1)

/-- Both existence and uniqueness at the packed interface. -/
theorem worker_fips (d : Digest) (b : Message) (out : Digest) :
    Admitted d b out ↔ Fips d b out := by
  rw [fips_iff,Admitted,parse_words]
  have fixed {t : Path} (ok : Worker.Trace (words b) (deserialize d) t) :
      serialize (feed (deserialize d) (t 16).1) = digest d b :=
    congrArg serialize (congrArg Prod.fst (Worker.result ok))
  constructor
  · rintro ⟨t,ok,rfl⟩
    exact fixed ok
  · rintro rfl
    have good := (Worker.unique (words b) (deserialize d) _).mpr rfl
    exact ⟨_,good,(fixed good).symm⟩

theorem caller_fips {p : Layout} {rom ram a : Nat} (v : Valid p rom ram)
    (sep : Separate p a) (b : Message) (r : RAM) (stamp : Nat) (tick : Clock) :
    Fips (serialize (original a r)) b (serialize (caller p a (raw b) r stamp tick)) := by
  rw [← worker_fips,Admitted,deserialize_serialize]
  have h := Worker.compression v sep (raw b) r stamp tick
  exact ⟨_, (h.1 _).mpr rfl, congrArg serialize h.2.2⟩

#print axioms join_at
#print axioms at_join
#print axioms parse_words
#print axioms deserialize_serialize
#print axioms serialize_deserialize
#print axioms has_schedule
#print axioms fixes_schedule
#print axioms rounds
#print axioms addBack_eq
#print axioms fips_iff
#print axioms worker_fips
#print axioms caller_fips

end SHA4.Packed
