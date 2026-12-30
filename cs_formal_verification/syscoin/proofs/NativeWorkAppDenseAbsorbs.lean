import NativeWorkAppDenseGates

/-!
Generate the standalone GKR hash sequence from the committed payloads.
A coefficient step records a digest view, without an extra hash.
All other steps start a raw draw from the result of seeded absorption.
The generation procedure receives neither the expected commitments nor
the verifier read log. The logs are checked as consequences.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAbsorbs
open RetainedEpilogue RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open DenseGkr (Cursor)
attribute [local irreducible] Blake.hashes Statement.hash

structure Op where
  size : Nat
  blocks : Nat
  deriving DecidableEq

def coeff : Op := ⟨24,0⟩

def width : DenseGkr.Kind → Nat
  | .product _ => 2
  | .standard .. => 1

def layer (k : DenseGkr.Kind) := List.replicate k.size coeff ++ [Op.mk k.count (width k)]
def plan := Op.mk 192 4 :: DenseGkr.plan.flatMap layer

theorem sizes : plan.length = 366 ∧ (plan.map Op.size).sum = 9156 ∧
    (plan.filter fun k => k.blocks == 0).length = 342 ∧
    (plan.map Op.blocks).sum = 47 ∧
    (plan.map fun op => op.blocks - 1).sum = 23 := by decide +kernel

structure Frame where
  seed : Seed
  tape : Words
  prior : Nat

structure Step where
  result : Frame
  reads : Words
  actions : Words

def generate (h : Hashes) (s : Frame) (k : Op) : Step :=
  let xs := s.tape.take k.size
  let a := GkrDigestSteps.commit s.prior (s.seed.get,xs)
  let d := h.chain s.seed xs
  let draw := Gkr.draw h d k.blocks
  let act := if k.blocks = 0 then a ++ GkrDigestSteps.digest s.prior d.get else a
  ⟨⟨draw.2,s.tape.drop k.size,s.prior+k.blocks⟩,VerifierReads.raw k.blocks draw.1,act⟩

def run (h : Hashes) : Frame → List Op → Step
  | s,[] => ⟨s,[],[]⟩
  | s,k::ks =>
    let first := generate h s k
    let rest := run h first.result ks
    ⟨rest.result,first.reads ++ rest.reads,first.actions ++ rest.actions⟩

theorem append (h : Hashes) (s : Frame) (xs ys : List Op) :
    run h s (xs ++ ys) =
      let x := run h s xs
      let y := run h x.result ys
      ⟨y.result,x.reads ++ y.reads,x.actions ++ y.actions⟩ := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons k ks ih => simp only [List.cons_append,run,ih,List.append_assoc]

def frame (s : Seed) (c : Cursor) : Frame := ⟨s,c.tape,c.prior⟩

structure Matches (x : Step) (c : Cursor) (s : Seed) (u : Cursor) : Prop where
  result : x.result = frame s u
  reads : c.reads = x.reads ++ u.reads
  actions : c.actions = x.actions ++ u.actions

variable {h : Hashes} {c u w : Cursor} {s t z : Seed}

theorem glue {xs ys : List Op}
    (left : Matches (run h (frame s c) xs) c t u)
    (right : Matches (run h (frame t u) ys) u z w) :
    Matches (run h (frame s c) (xs ++ ys)) c z w := by
  rw [append]
  simp only [left.result]
  exact ⟨right.result,by rw [left.reads,right.reads]; exact (List.append_assoc ..).symm,
    by rw [left.actions,right.actions]; exact (List.append_assoc ..).symm⟩

theorem take_prefix {xs ys : Words} {n : Nat} (m : xs.take n = ys) :
    xs = ys ++ xs.drop n := by rw [← m,List.take_append_drop]

theorem coefficient {ps : List Ext.Elem} {q : Gkr.Request} {m : DenseGkr.End}
    (ok : DenseGkr.consume h ps s q c = some m) :
    Matches (run h (frame s c) (List.replicate ps.length coeff)) c m.seed m.rest := by
  induction ps generalizing s q c m with
  | nil =>
    simp only [DenseGkr.consume,Option.some.injEq] at ok
    cases ok
    exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    rw [DenseGkr.consume] at ok
    split at ok <;> try contradiction
    rename_i check
    obtain ⟨y,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨res,read,act⟩ := ih tail
    obtain ⟨_,_,_,_,_,direct⟩ := DenseGkr.checked_round check
    rw [List.length_cons,List.replicate_succ,run]
    refine ⟨res,read,?_⟩
    have eq : c.actions = DenseGkr.direct h s c ++ c.next.actions := take_prefix direct
    rw [act] at eq
    rw [List.append_assoc]
    exact eq

theorem buffer {n b : Nat} (positive : 0 < b)
    (ok : c.absorb s (c.tape.take n)
      (VerifierReads.raw b (Gkr.draw h (h.chain s (c.tape.take n)) b).1) b = some u) :
    Matches (run h (frame s c) [⟨n,b⟩]) c
      (Gkr.draw h (h.chain s (c.tape.take n)) b).2 (u.skip n) := by
  simp only [DenseGkr.Cursor.absorb] at ok
  split at ok <;> try contradiction
  rename_i test
  simp only [Bool.and_eq_true,beq_iff_eq] at test
  cases ok
  refine ⟨rfl,?_,?_⟩
  · rw [run,run,List.append_nil]
    exact take_prefix test.2
  · simp only [run,List.append_nil,generate,frame,ite_eq_right (Nat.ne_of_gt positive)]
    exact take_prefix test.1

theorem seed {k : DenseGkr.Kind} {layer : Gkr.Layer} {m : DenseGkr.End}
    {xs : Words} {y : Gkr.Layer}
    (ok : DenseGkr.transition h k layer m xs = some y) :
    y.seed = (Gkr.draw h (h.chain m.seed xs) (width k)).2 := by
  cases k with
  | product =>
    simp only [DenseGkr.transition,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rfl
  | standard =>
    cases ok
    rfl

theorem run_layer {a y : DenseGkr.State} {k : DenseGkr.Kind}
    (ok : DenseGkr.runLayer h a k = some y) :
    Matches (run h (frame a.layer.seed a.rest) (layer k)) a.rest y.layer.seed y.rest := by
  simp only [DenseGkr.runLayer,Bind.bind,Option.bind_eq_some_iff,guard,pure] at ok
  obtain ⟨_,shape,m,walk,_,_,r,transition,u,absorbed,eq⟩ := ok
  split at shape <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  have pre := coefficient walk
  rw [valid.1] at pre
  cases eq
  change Matches _ _ r.seed (u.skip k.count)
  rw [seed transition]
  apply glue pre
  cases k <;> exact buffer (by simp [width]) absorbed

theorem run_layers {a y : DenseGkr.State} {ks : List DenseGkr.Kind}
    (ok : ks.foldlM (DenseGkr.runLayer h) a = some y) :
    Matches (run h (frame a.layer.seed a.rest) (ks.flatMap layer)) a.rest y.layer.seed y.rest := by
  induction ks generalizing a with
  | nil =>
    cases Option.some.inj (show some a = some y from ok)
    exact ⟨rfl,rfl,rfl⟩
  | cons k ks ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,head,tail⟩ := ok
    rw [List.flatMap_cons]
    exact glue (run_layer head) (ih tail)

theorem move {xs raw : Words} {n : Nat} (i : Nat)
    (ok : c.absorb s xs raw n = some u) : (c.skip i).absorb s xs raw n = some (u.skip i) := by
  have commute : (c.skip i).absorb s xs raw n =
      (c.absorb s xs raw n).map (fun a => a.skip i) := by
    simp only [DenseGkr.Cursor.skip]
    simp only [DenseGkr.Cursor.absorb]
    split <;> rfl
  rw [commute,ok,Option.map_some]

theorem skip (a : Cursor) : (a.skip 138).skip 192 = a.skip 330 := by
  simp only [DenseGkr.Cursor.skip,Nat.add_assoc,List.drop_drop]

def incoming (v : View) (e : Words) (l r : Word) :=
  (Gkr.draw Blake.hashes (DenseGates.lookup v e l r) 2).2

def beginAt (v : View) (e tape calls reads actions : Words) (l r : Word) : Cursor :=
  ⟨138,tape.drop 138,calls,3,reads.drop (DenseGates.lookupRead v e l r).length,actions⟩

variable {v : View} {e ref tape calls reads actions : Words} {a : DenseGkr.State} {l r : Word}

theorem first_buffer (c u : Cursor) (h : Hashes) (s : Seed)
    (ok : c.absorb s ((c.tape.drop 138).take 192)
      (VerifierReads.raw 4 (Gkr.draw h (h.chain s ((c.tape.drop 138).take 192)) 4).1) 4 = some u) :
    Matches (run h (frame s (c.skip 138)) [⟨192,4⟩]) (c.skip 138)
      (Gkr.draw h (h.chain s ((c.tape.drop 138).take 192)) 4).2 (u.skip 330) := by
  have d := buffer (h := h) (c := c.skip 138) (n := 192) (b := 4)
    (s := s) (u := u.skip 138) (by decide) (move 138 ok)
  rw [skip] at d
  exact d

theorem first_seed (v : View) (e : Words) (l r : Word) (xs : Words) :
    (DenseGkr.start v e l r xs).seed =
      (Gkr.draw Blake.hashes (Blake.hashes.chain (incoming v e l r) xs) 4).2 := by
  simp only [DenseGkr.start,incoming,DenseGates.lookup]

theorem start (ok : DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a)
    (lo : tape[136]? = some l) (hi : tape[137]? = some r) :
    let c := beginAt v e tape calls reads actions l r
    Matches (run Blake.hashes (frame (incoming v e l r) c) [⟨192,4⟩]) c a.layer.seed a.rest := by
  simp only [DenseGkr.begin?,Bind.bind,Option.bind_eq_some_iff,guard,pure] at ok
  obtain ⟨_,_,_,_,x,left,y,right,_,_,_,_,u,absorbed,eq⟩ := ok
  have first : x = l := Option.some.inj (left.symm.trans lo)
  have second : y = r := Option.some.inj (right.symm.trans hi)
  subst x y
  cases eq
  let init : Cursor := ⟨0,tape,calls,3,reads.drop (DenseGates.lookupRead v e l r).length,actions⟩
  have proof := first_buffer init u Blake.hashes (incoming v e l r)
  simp only [init,DenseGates.lookupRead,DenseGates.header,incoming,DenseGates.lookup] at proof
  dsimp only
  rw [first_seed]
  simp only [beginAt,DenseGates.lookupRead,DenseGates.header,incoming,DenseGates.lookup]
  exact proof absorbed

def prefixRun (v : View) (e tape : Words) (l r : Word) :=
  run Blake.hashes ⟨incoming v e l r,tape.drop 138,3⟩ plan

theorem run_width {ks : List Op} (h : Hashes) (f : Frame) :
    (run h f ks).result.prior = f.prior + (ks.map Op.blocks).sum := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih =>
    rw [run]
    simp only [ih,generate,List.map_cons,List.sum_cons,Nat.add_assoc]

attribute [local irreducible] run DenseGkr.plan
theorem prefix_match (ok : DenseWhir.front v e ref tape calls reads actions = some a)
    (lo : tape[136]? = some l) (hi : tape[137]? = some r) :
    let x := prefixRun v e tape l r
    x.result = ⟨a.layer.seed,tape.drop 9294,50⟩ ∧
      reads = DenseGates.lookupRead v e l r ++ x.reads ++ a.rest.reads ∧
      actions = x.actions ++ a.rest.actions := by
  have work := DenseGates.first ok lo hi
  have pre := DenseWhir.from_prefix ok
  have suffix := (DenseGkr.checked_prefix pre).2.2.1
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at pre
  obtain ⟨y,begun,layers⟩ := pre
  have init := start begun lo hi
  dsimp only at init
  have eq := glue init (run_layers layers)
  change Matches (prefixRun v e tape l r) (beginAt v e tape calls reads actions l r)
    a.layer.seed a.rest at eq
  dsimp only
  refine ⟨?_,?_,eq.actions⟩
  · rw [eq.result,frame,suffix]
    have prior : a.rest.prior = 50 := by
      have width := run_width (ks := plan) Blake.hashes
        (frame (incoming v e l r) (beginAt v e tape calls reads actions l r))
      change (prefixRun v e tape l r).result.prior = 3 + (plan.map Op.blocks).sum at width
      rw [eq.result,sizes.2.2.2.1] at width
      exact width
    rw [prior]
  · rw [List.append_assoc,← eq.reads]
    exact take_prefix work

attribute [local semireducible] run

def output (x : Step) := (x.result.seed,x.reads,x.actions)

theorem local_run (h : Hashes) (ks : List Op) (s : Seed) (i : Nat) {xs ys : Words}
    (same : xs.take (ks.map Op.size).sum = ys.take (ks.map Op.size).sum) :
    output (run h ⟨s,xs,i⟩ ks) = output (run h ⟨s,ys,i⟩ ks) := by
  induction ks generalizing s i xs ys with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons] at same
    have head := congrArg (List.take k.size) same
    simp only [List.take_take,Nat.min_eq_left (Nat.le_add_right _ _)] at head
    have rest := congrArg (List.drop k.size) same
    simp only [List.drop_take,Nat.add_sub_cancel_left] at rest
    let d := h.chain s (ys.take k.size)
    have eq := ih (Gkr.draw h d k.blocks).2 (i+k.blocks) rest
    simp only [output,Prod.mk.injEq] at eq
    obtain ⟨a,b,c⟩ := eq
    unfold d at a b c
    simp only [output,run,generate,head,a,b,c]

theorem cut (v : View) (e : Words) (l r : Word) {xs ys : Words}
    (same : xs.take 9294 = ys.take 9294) :
    output (prefixRun v e xs l r) = output (prefixRun v e ys l r) := by
  apply local_run
  rw [sizes.2.1]
  have eq := congrArg (List.drop 138) same
  rw [List.drop_take,List.drop_take] at eq
  exact eq

theorem launch (ok : DenseWhir.front v e ref tape calls reads actions = some a)
    (lo : tape[136]? = some l) (hi : tape[137]? = some r) :
    let computed := prefixRun v e (tape.take 9294) l r
    computed.result.seed = a.layer.seed ∧
    reads = DenseGates.lookupRead v e l r ++ computed.reads ++ a.rest.reads ∧
    actions = computed.actions ++ a.rest.actions := by
  have eq := cut v e l r (xs := tape.take 9294) (ys := tape) (by rw [List.take_take,Nat.min_self])
  simp only [output,Prod.mk.injEq] at eq
  obtain ⟨s,t,u⟩ := prefix_match ok lo hi
  dsimp only
  rw [eq.1,eq.2.1,eq.2.2,s]
  exact ⟨rfl,t,u⟩

#print axioms sizes
#print axioms append
#print axioms glue
#print axioms take_prefix
#print axioms coefficient
#print axioms buffer
#print axioms seed
#print axioms run_layer
#print axioms run_layers
#print axioms move
#print axioms skip
#print axioms first_buffer
#print axioms first_seed
#print axioms start
#print axioms run_width
#print axioms prefix_match
#print axioms local_run
#print axioms cut
#print axioms launch

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAbsorbs
