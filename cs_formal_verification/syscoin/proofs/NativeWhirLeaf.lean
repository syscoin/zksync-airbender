import NativeWhirStart
import NC4Round

/-! SYSCOIN. Each initial-round query reads memory, witness and setup
fields in that order. Sibling requests are interleaved, using three
independent stacks and the exact corresponding GKR cap. No sibling
schedule, setup choice, or lower digest is pre-supplied. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Word Words Event Plan Walk Digest stream)
open NC4.Sidecar.Setup (Nodes cap Cache)
open NC4.Sidecar.Stack (Item climb checkDuplicate)
open RetainedEpilogue.Counted (explicit_stream)

def nodes (ws : Words) : Nodes := fun i b => atWord ws ((i-16)*8+b.val)

theorem cap_exact {ws : Words} (len : ws.length = 128) : cap (nodes ws) = ws := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 128
  · have h := NC4.Sidecar.Path.flat_index (nodes ws) 16 (i/8)
      (by omega) (⟨i%8,by omega⟩ : Fin 8)
    have same : i/8*8 + i%8 = i := by omega
    change (cap (nodes ws))[i/8*8+i%8]? =
      some (atWord ws ((16+i/8-16)*8+i%8)) at h
    rw [Nat.add_sub_cancel_left,same] at h
    rw [h,atWord,List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by rw [NC4.Sidecar.Setup.cap_length];omega),
        List.getElem?_eq_none (by omega)]

theorem cap_roles {p : Initial} (hp : p.shape) :
    cap (nodes p.memory) = p.memory ∧ cap (nodes p.witness) = p.witness ∧
    cap (nodes p.setup) = p.setup :=
  ⟨cap_exact hp.2.2.1,cap_exact hp.2.2.2,cap_exact hp.2.1⟩

def digest (seed : Seed) : Digest := seed.get

def leafHash (ws : Words) := digest (Blake.hashes.hash ws)

def parent (a b : Digest) := leafHash (List.ofFn a ++ List.ofFn b)

/-- The inherited Digest is a function. Materializing its eight words once
per level avoids reevaluating a whole child path for every limb. -/
def joinHash (a b : Digest) : Seed := Blake.hashes.hash (List.ofFn a ++ List.ofFn b)

def rise {R : Type} (u : Nodes) (i j : Nat) (finish : List Item → Plan R) :
    Nat → Nat → List Item → Seed → Plan R
  | 0, _, s, d =>
    if List.ofFn d = List.ofFn (NC4.Sidecar.Stack.readCap u i) then finish s else .reject
  | n+1, l, s, d =>
    match NC4.Sidecar.Stack.decideLevel i j l s with
    | .reuse left rest => rise u i j finish n (l+1) rest (joinHash left d)
    | .defer => if s.length < 21 then finish (⟨l,d.get⟩::s) else .reject
    | .ask => NC4.Sidecar.Path.request (NC4.Sidecar.Path.queryAt u i l) fun w =>
        let other := NC4.Sidecar.Stack.decode w
        rise u i j finish n (l+1) s
          (if (i >>> l) &&& 1 = 1 then joinHash other d else joinHash d other)

theorem rise_eq {R : Type} (u : Nodes) (i j : Nat) (finish : List Item → Plan R)
    (n l : Nat) (s : List Item) (d : Seed) :
    rise u i j finish n l s d = climb parent u i j finish n l s d.get := by
  induction n generalizing l s d with
  | zero => rfl
  | succ n ih =>
    rw [rise,climb]
    cases NC4.Sidecar.Stack.decideLevel i j l s with
    | defer => rfl
    | reuse left rest => exact ih (l+1) rest (joinHash left d)
    | ask =>
      apply congrArg (NC4.Sidecar.Path.request _)
      funext w
      dsimp only
      unfold NC4.Sidecar.Path.combine
      split <;> exact ih _ _ _

structure Saved where
  stack : List Item := []
  held : Option Digest := none

structure Leaf where
  saved : Saved
  data : Words

def path (capWords : Words) (i j : Nat) (prev : Option Nat) (s : Saved)
    (ws : Words) : Plan Leaf :=
  let d := Blake.hashes.hash ws
  requireOK (checkDuplicate i prev s.held d.get) <|
  if j = i then .done ⟨⟨s.stack,some d.get⟩,ws⟩
  else rise (nodes capWords) i j (fun after => .done ⟨⟨after,none⟩,ws⟩)
    cfg.depth 0 s.stack d

def leaf (cols : Nat) (capWords : Words) (i j : Nat) (prev : Option Nat) (s : Saved) :=
  readFields (2*cols) (path capWords i j prev s)

structure Paths where
  memory : Saved := {}
  witness : Saved := {}
  setup : Saved := {}

structure Triple where
  mem : Leaf
  wit : Leaf
  setup : Leaf

def Triple.paths (x : Triple) : Paths := ⟨x.mem.saved,x.wit.saved,x.setup.saved⟩
def Triple.words (x : Triple) := x.mem.data ++ x.wit.data ++ x.setup.data

def openThree (p : Initial) (i j : Nat) (prev : Option Nat) (s : Paths) : Plan Triple :=
  bind (leaf cfg.memory p.memory i j prev s.memory) fun mem =>
  bind (leaf cfg.witness p.witness i j prev s.witness) fun wit =>
  bind (leaf cfg.setup p.setup i j prev s.setup) fun setup =>
  .done ⟨mem,wit,setup⟩

variable {t : Cache} {es : List Event} {i j n : Nat} {prev : Option Nat}
  {s : Saved} {ws : Words} {l : Leaf} {p : Initial} {ps : Paths} {x : Triple}

theorem path_read {A : Type} (width : Nat) (k : Words → Plan A) :
    NC4.Sidecar.Path.readWords width k = readN width k := by
  induction width generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [NC4.Sidecar.Path.readWords,readN]
    exact congrArg (Plan.read (fun _ => true)) (funext fun _ => ih _)

theorem climb_data {k : Nat} {stack : List Item} {d : Digest} {words : Words}
    (w : Walk t (climb parent (nodes ws) i j (fun after =>
      .done (Leaf.mk ⟨after,none⟩ words)) n k stack d) es l) :
    l.data = words := by
  induction n generalizing k stack d es with
  | zero =>
    rw [climb] at w
    split at w <;> cases w
    rfl
  | succ n ih =>
    rw [climb] at w
    split at w
    · exact ih w
    · split at w <;> cases w
      rfl
    · unfold NC4.Sidecar.Path.request at w
      cases w with
      | cached next =>
        unfold NC4.Sidecar.Path.follow at next
        split at next
        · rw [path_read] at next
          obtain ⟨_,_,_,_,after⟩ := splitRead next
          exact ih after
        · exact ih next

theorem leaf_shape (w : Walk t (leaf n ws i j prev s) es l) :
    l.data.length = 2*n ∧ l.data.all canonical = true ∧
    ∃ tail, es = l.data.map Event.explicit ++ tail ∧
      Walk t (path ws i j prev s l.data) tail l := by
  obtain ⟨ys,tail,len,valid,rfl,pathOk⟩ := fields_iff.mp w
  have same : l.data = ys := by
    unfold path at pathOk
    obtain ⟨_,walk⟩ := splitGuard pathOk
    split at walk
    · cases walk; rfl
    · rw [rise_eq] at walk
      exact climb_data walk
  rw [same]
  exact ⟨len,valid,tail,rfl,pathOk⟩

structure Interleave (t : Cache) (p : Initial) (i j : Nat) (prev : Option Nat)
    (s : Paths) (es : List Event) (x : Triple) : Prop where
  split : ∃ e0 e1 e2, es = e0 ++ (e1 ++ e2) ∧
    Walk t (leaf cfg.memory p.memory i j prev s.memory) e0 x.mem ∧
    Walk t (leaf cfg.witness p.witness i j prev s.witness) e1 x.wit ∧
    Walk t (leaf cfg.setup p.setup i j prev s.setup) e2 x.setup
  memory : x.mem.data.length = 76
  witness : x.wit.data.length = 116
  setup : x.setup.data.length = 20
  width : x.words.length = 212
  canonicalFields : x.words.all canonical = true

theorem interleaved (w : Walk t (openThree p i j prev ps) es x) :
    Interleave t p i j prev ps es x := by
  obtain ⟨mem,a,_,rfl,ma,w0⟩ := splitBind w
  obtain ⟨wit,b,_,rfl,wb,w1⟩ := splitBind w0
  obtain ⟨setup,c,_,rfl,sc,last⟩ := splitBind w1
  cases last
  obtain ⟨la,ca,_⟩ := leaf_shape ma
  obtain ⟨lb,cb,_⟩ := leaf_shape wb
  obtain ⟨lc,cc,_⟩ := leaf_shape sc
  refine ⟨⟨a,b,c,by rw [List.append_nil],ma,wb,sc⟩,la,lb,lc,?_,?_⟩
  · simp only [Triple.words,List.length_append,la,lb,lc]; rfl
  · simp only [Triple.words,List.all_append,ca,cb,cc,Bool.and_self]

#print axioms rise_eq
#print axioms cap_roles
#print axioms leaf_shape
#print axioms interleaved
end RetainedEpilogue.Unified.Whir
