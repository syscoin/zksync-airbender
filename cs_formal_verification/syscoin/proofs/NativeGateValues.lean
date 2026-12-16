import NativeGateBounds

/-! SYSCOIN. The native140 unified main layers use one evaluation lane.
Coordinates of each cache relation are read after the layer-specific
regular/extra permutation. The top-word shift precedes field conversion. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1700000

namespace RetainedEpilogue.Unified.Gkr.Generated
open NC4.Sidecar (Words)
open RetainedEpilogue.Unified.Ext

structure Context where
  external : Words
  top : Words
  lookup : Words

def Context.additive (q : Context) := get q.lookup 1
def Context.alpha (q : Context) := get q.lookup 0

def converted (n : Nat) : Elem := Poly.raw (n*R)

def ramRow (q : Context) (xs : Words) (j : Nat) (long : Bool) : Elem :=
  let base := add (get q.external 6) one
  let low := add base (mul (get q.external 0) (get xs 93))
  let top := converted ((atWord q.top j <<< 10).toNat)
  let high := add low (mul (get q.external 1) (add (get xs 94) top))
  if long then
    let cols := if j = 0 then [85,86,83,84] else [89,90,87,88]
    (cols.zipIdx 2).foldl (fun a e => add a (mul (get q.external e.2) (get xs e.1))) high
  else high

def Block.values (q : Context) (xs : Words) : Block → List Elem
  | .poly p => [Poly.eval p xs]
  | .simple gs => Simple.values gs q.additive xs
  | .ram long => [mul (ramRow q xs 0 long) (ramRow q xs 1 long)]

def values (q : Context) (i : Nat) (xs : Words) :=
  (blocks i).reverse.flatMap (Block.values q xs)

def accumulator (q : Context) (i : Nat) (base : Elem) (xs : Words) :=
  horner (values q i xs) base

def finalCheck (q : Context) (i : Nat) (s : Layer) (m : EndRounds) (xs : Words) :=
  equal (mul (accumulator q i s.base xs) m.req.weight) m.req.claim

def weighted (bits : List Elem) (base : Elem) : Elem :=
  (bits.foldl (fun a x => (add a.1 (mul a.2 x),add a.2 a.2)) (zero,base)).1

def rangeCheck (free : Nat) (point : List Elem) : Elem :=
  (point.drop free).foldl (fun a x => mul a (sub one x)) (weighted (point.take free) one)

def virtuals (s : Layer) :=
  equal (rangeCheck 16 s.point) (s.claims[106]?.getD zero) &&
  equal (rangeCheck 19 s.point) (s.claims[107]?.getD zero) &&
  equal (weighted (s.point.take 14) (converted 4)) (s.claims[108]?.getD zero) &&
  equal (weighted (s.point.drop 14) one) (s.claims[109]?.getD zero)

def cacheCheck (q : Context) (i : Nat) (s : Layer) : Bool :=
  match i with
  | 1 => Lookup.verify relations.l1 q.alpha s.claims
  | 0 => Lookup.verify relations.l0 q.alpha s.claims &&
      Permutation.verify relations.perm q.external s.claims && virtuals s
  | _ => true

def checks (external : Words) (p : Initial) (lookup : Words) : Gkr.Checks :=
  let q : Context := ⟨external,p.tops,lookup⟩
  ⟨finalCheck q,cacheCheck q⟩

theorem Block.width (q : Context) (xs : Words) (g : Block) :
    (g.values q xs).length = g.terms := by
  cases g with
  | simple gs => exact Simple.count gs _ _
  | _ => rfl

theorem width (q : Context) (i : Nat) (xs : Words) : (values q i xs).length = total i := by
  rw [values,List.length_flatMap]
  simp only [Block.width,List.map_reverse,List.sum_reverse,total]

theorem lane_count (q : Context) (xs : Words) (c : Config) (mem : c ∈ Gkr.stages) :
    (values q c.idx xs).length = c.used + if c.idx = 0 then 79 else 0 := by
  rw [width,(profile c mem).2.2]

theorem evaluation_order (q : Context) (i : Nat) (base : Elem) (xs : Words) :
    accumulator q i base xs = (blocks i).foldl
      (fun acc g => Simple.hornerFrom (g.values q xs) base acc) zero := by
  unfold accumulator horner values
  suffices ∀ gs : List Block, ∀ acc : Elem,
      (gs.reverse.flatMap (Block.values q xs)).foldr (fun x a => add x (mul a base)) acc =
      gs.foldl (fun a g => Simple.hornerFrom (g.values q xs) base a) acc from this _ _
  intro gs
  induction gs with
  | nil => intro; rfl
  | cons g gs ih =>
    intro acc
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.foldr_append,List.foldl_cons,ih]
    rfl

theorem opening (q : Context) (i : Nat) (s : Layer) (m : EndRounds) (xs : Words)
    (ok : finalCheck q i s m xs) :
    (mul (accumulator q i s.base xs) m.req.weight).raw = m.req.claim.raw := by
  have h := beq_iff_eq.mp ok
  funext i
  have e := congrArg (fun ys => ys[i.val]?) h
  simpa only [List.getElem?_ofFn,i.isLt,dite_eq_left,Option.some.injEq] using e

#print axioms width
#print axioms lane_count
#print axioms evaluation_order
#print axioms opening
end RetainedEpilogue.Unified.Gkr.Generated
