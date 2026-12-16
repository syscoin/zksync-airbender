import NativeRoute

/-! SYSCOIN. Positive, block-specific semantics of a successfully read Sysgeth
index. A history seek returns a height at or above its requested lower bound.
This model does not establish the database implementation or its maintenance. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

namespace V33.NativeRoute
open NativeChain.Boundary
open V33.Guest (Buf be)

abbrev Block := BitVec 256

structure View where
  height : Nat
  block : Block

/-- Current block selection for eth_call, or its canonical parent while
executing/replaying a non-genesis transaction. -/
structure Context where
  number : Nat
  block : Block
  parent : Block
  active : Bool

def selected (c : Context) : View := ⟨c.number,c.block⟩
def prior (c : Context) : View := ⟨c.number-1,c.parent⟩

def start (height : Nat) : Nat := if height ≥ 50001 then height - 50001 + 1 else 0

structure Index where
  head : Nat
  floor : Nat
  canonical : Nat → Block
  journal : Nat → List Buf
  live : Buf → Nat
  seek : Buf → (lo : Nat) → Option { height : Nat // lo ≤ height }

def Available (db : Index) (v : View) : Prop :=
  v.block ≠ 0 ∧ db.canonical v.height = v.block ∧ v.height ≤ db.head ∧
  db.floor ≤ start v.height

instance (db : Index) (v : View) : Decidable (Available db v) := by
  unfold Available
  infer_instance

/-- A positive live refcount must have a corresponding publication. This is
an invariant to prove separately over import, expiry, restart and rewind. -/
def LiveBacked (db : Index) (v : View) : Prop :=
  v.height = db.head → ∀ q, 0 < db.live (typed q) →
    ∃ h, start db.head ≤ h ∧ h ≤ db.head ∧ typed q ∈ db.journal h

def readAt (db : Index) (v : View) (entry : Buf) : Option Bool :=
  if ¬Available db v then none else
  if v.height = db.head then some (decide (0 < db.live entry)) else
  match db.seek entry (start v.height) with
  | none => some false
  | some h =>
    if v.height < h.val then some false else
    if entry ∈ db.journal h.val then some true else none

theorem window (n h : Nat) :
    (start n ≤ h ∧ h ≤ n) ↔ (h ≤ n ∧ n - h < 50001) := by
  unfold start
  split <;> omega

theorem positive {db : Index} {v : View} {q : Hash}
    (live : LiveBacked db v) (hit : readAt db v (typed q) = some true) :
    Available db v ∧ ∃ h, h ≤ v.height ∧ v.height - h < 50001 ∧ typed q ∈ db.journal h := by
  unfold readAt at hit
  split at hit
  · contradiction
  rename_i visible
  refine ⟨Classical.byContradiction visible,?_⟩
  split at hit
  · rename_i head
    obtain ⟨h,l,u,row⟩ := live head q (of_decide_eq_true (Option.some.inj hit))
    rw [head]
    exact ⟨h,u,((window _ _).mp ⟨l,u⟩).2,row⟩
  · split at hit
    · contradiction
    rename_i h _
    split at hit
    · contradiction
    rename_i le
    split at hit
    · exact ⟨h.val,by omega,((window _ _).mp ⟨h.property,by omega⟩).2,by assumption⟩
    · contradiction

def zero : Hash := fun _ => 0
def selector : Buf := [0x19,0x8a,0x27,0xaa]
def query (q : Hash) : Buf := be 4 0x198a27aa ++ List.ofFn q

/-- 0x67 is selected only in the active rules. Ordinary 0x63 reads are outside
this interface. The raw argument has no PoDA prefix until storage lookup. -/
def invoke (db : Index) (v : View) (active : Bool) (address : BitVec 160)
    (input : Buf) : Option Buf := do
  if active = false ∨ address ≠ 0x67 ∨ input.length ≠ 36 ∨ input.take 4 ≠ selector then none
  else
    let arg := input.drop 4
    let present ← readAt db v (2 :: arg)
    some (if present then arg else List.ofFn zero)

theorem query_bytes (q : Hash) :
    (query q).length = 36 ∧ (query q).take 4 = selector ∧
    (query q).drop 4 = List.ofFn q ∧ 2 :: (query q).drop 4 = typed q := by
  have sel : be 4 0x198a27aa = selector := by decide
  have len : selector.length = 4 := rfl
  unfold query
  rw [sel,List.take_left' len,List.drop_left' len,List.length_append,len,List.length_ofFn]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem response (db : Index) (v : View) (q : Hash) :
    invoke db v true 0x67 (query q) =
    (readAt db v (typed q)).map (fun ok => if ok then List.ofFn q else List.ofFn zero) := by
  obtain ⟨length,sel,arg,tag⟩ := query_bytes q
  unfold invoke
  simp only [length,sel,ne_eq,not_true_eq_false,Bool.true_eq_false,or_self,↓reduceIte]
  rw [tag,arg]
  cases readAt db v (typed q) <;> rfl

theorem echo_iff (db : Index) (v : View) (active : Bool) (q : Hash) (nz : q ≠ zero) :
    invoke db v active 0x67 (query q) = some (List.ofFn q) ↔
    active = true ∧ readAt db v (typed q) = some true := by
  cases active with
  | false => simp [invoke]
  | true =>
    rw [response]
    have diff : List.ofFn zero ≠ List.ofFn q := fun e => nz (ofFn_eq e.symm)
    cases readAt db v (typed q) with
    | none => simp
    | some x => cases x <;> simp only [Option.map_some,Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq,diff,true_and]

def verify (k : Keccak) (db : Index) (v : View) (active : Bool) (identity : Hash)
    (inputs proof : List (BitVec 256)) : Prop :=
  match inputs, proof with
  | [s], [] =>
    let q := k (abiWords identity s)
    q ≠ zero ∧ invoke db v active 0x67 (query q) = some (List.ofFn q)
  | _, _ => False

theorem verify_shape {k : Keccak} {db : Index} {v : View} {active : Bool} {i : Hash}
    {xs p : List (BitVec 256)} (ok : verify k db v active i xs p) :
    ∃ s, xs = [s] ∧ p = [] ∧ active = true ∧ k (abiWords i s) ≠ zero ∧
       readAt db v (typed (k (abiWords i s))) = some true := by
  unfold verify at ok
  split at ok
  · rename_i s
    obtain ⟨nz,hit⟩ := ok
    obtain ⟨enabled,row⟩ := (echo_iff _ _ _ _ nz).mp hit
    exact ⟨s,rfl,rfl,enabled,nz,row⟩
  · contradiction

theorem verify_iff (k : Keccak) (db : Index) (v : View) (active : Bool) (i s : Hash) :
    verify k db v active i [uint s] [] ↔
    let q := k (List.ofFn i ++ List.ofFn s)
    q ≠ zero ∧ active = true ∧ readAt db v (typed q) = some true := by
  simp only [verify,abiWords,uint_bytes]
  exact and_congr_right (fun nz => echo_iff _ _ _ _ nz)

#print axioms window
#print axioms positive
#print axioms query_bytes
#print axioms response
#print axioms echo_iff
#print axioms verify_shape
#print axioms verify_iff
end V33.NativeRoute
