import NativeWorkAppDenseAddress

/-!
Product-layer propagation in the recorded two-column verifier. The
last product step hands a pair of interpolations to the standard
circuit. It has no further pair of product children. Events preserve
the observed transcript states and the order of all four children.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseProduct
open RetainedEpilogue.Unified RetainedEpilogue.Unified.Gkr
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open NativeSampler.Layer (interp)
open DenseGkr (terms combine splitAt splitPair splitCoord received)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
noncomputable section

def value (f : Nat → L) (p : List L) :=
  interp (fun bs => f (Weighted.index bs)) p

def RightAt (f g : Nat → L) : Nat → Layer → Prop
  | 0, a => Host.Tower.decode a.request.claim =
      combine (Host.Tower.decode a.base)
        (value f (a.point.map Host.Tower.decode),value g (a.point.map Host.Tower.decode))
  | k+1, a => Local.correct (terms f g k (Host.Tower.decode a.base)) [] a.point a.request

theorem last_split (f : Nat → L) (x : L) (p : List L) :
    value f (x::p) = DenseGkr.line x (DenseGkr.interpolate f 0 p) := by
  rw [value,interp]
  rfl

theorem next_iff (h : Hashes) (m : DenseGkr.End) (xs : Words) (f g : Nat → L) (k : Nat) :
    let a := splitPair h m xs
    let r := Host.Tower.decode (splitCoord h m xs)
    let truth := DenseGkr.expected f g k (m.point.map Host.Tower.decode)
    RightAt f g k a ↔ Host.Tower.decode a.request.claim =
      combine (Host.Tower.decode a.base) (splitAt r truth) := by
  cases k with
  | zero =>
    dsimp only
    rw [RightAt,show (splitPair h m xs).point = splitCoord h m xs :: m.point from rfl,
      List.map_cons,last_split,last_split]
    rfl
  | succ k => exact DenseGkr.next_correct h m xs f g k

def RoundLoss (h : Hashes) (ts : Local.Terms) (a : DenseGkr.State) (i : Nat) :=
  ∃ z, (Local.scan h ts a.layer.point a.layer.seed a.layer.request [] a.rest.tape)[i]? = some z ∧
    Local.loss z.1 z.2

def SplitLoss (f g : Nat → L) (k : Nat) (h : Hashes) (m : DenseGkr.End)
    (xs : Words) (i : Nat) :=
  let r := Host.Tower.decode (splitCoord h m xs)
  let b := Host.Tower.decode (splitPair h m xs).base
  let truth := DenseGkr.expected f g k (m.point.map Host.Tower.decode)
  (i = 0 ∧ received xs ≠ truth ∧ splitAt r (received xs) = splitAt r truth) ∨
  (i = 1 ∧ splitAt r (received xs) ≠ splitAt r truth ∧
    combine b (splitAt r (received xs)) = combine b (splitAt r truth))

def Event (f g : Nat → L) (k : Nat) (h : Hashes) (a : DenseGkr.State) (i : Nat) :=
  let s := a.layer
  RoundLoss h (terms f g k (Host.Tower.decode s.base)) a i ∨
    ∃ m j, DenseGkr.consume h s.point s.seed s.request a.rest = some m ∧
      i = s.point.length+j ∧ SplitLoss f g k h m (m.rest.tape.take 24) j

theorem event_bound {f g : Nat → L} {k i : Nat} {h : Hashes} {a : DenseGkr.State}
    (hit : Event f g k h a i) : i < a.layer.point.length+2 := by
  rcases hit with ⟨z,get,_⟩ | ⟨m,j,_,eq,⟨zero,_⟩|⟨one,_⟩⟩
  · have lt := (List.getElem?_eq_some_iff.mp get).choose
    rw [Local.scan_length] at lt
    omega
  · omega
  · omega

theorem next_or_event {h : Hashes} {a b : DenseGkr.State} {dim : Nat}
    (f g : Nat → L) (k : Nat)
    (ok : DenseGkr.runLayer h a (.product dim) = some b)
    (wrong : ¬ RightAt f g (k+1) a.layer) :
    (∃ i, Event f g k h a i) ∨ ¬ RightAt f g k b.layer := by
  simp only [DenseGkr.runLayer,Bind.bind,Option.bind_eq_some_iff,guard,pure] at ok
  obtain ⟨_,_,m,walk,_,_,a',tr,_,_,eq⟩ := ok
  simp only [DenseGkr.transition,Bind.bind,Option.bind_eq_some_iff,guard,pure] at tr
  obtain ⟨_,valid,out⟩ := tr
  split at valid <;> try contradiction
  rename_i gate
  cases out
  cases eq
  let xs := m.rest.tape.take 24
  rcases DenseGkr.child_loss f g k walk (xs := xs) gate wrong with loss|diff
  · obtain ⟨z,mem,bad⟩ := loss
    obtain ⟨i,hi,get⟩ := List.mem_iff_getElem.mp mem
    exact .inl ⟨i,.inl ⟨z,(List.getElem?_eq_some_iff.mpr ⟨hi,get⟩),bad⟩⟩
  · rcases DenseGkr.keep_children h m xs _ diff with s|b|last
    · exact .inl ⟨_,.inr ⟨m,0,walk,rfl,.inl ⟨rfl,s⟩⟩⟩
    · exact .inl ⟨_,.inr ⟨m,1,walk,rfl,.inr ⟨rfl,b⟩⟩⟩
    · exact .inr (fun yes => last ((next_iff h m xs f g k).mp yes))


open DenseGkr (State runLayer)

def products := (List.range 20).map (fun j => DenseGkr.Kind.product (4+j))
def standards := [DenseGkr.Kind.standard 2 4,.standard 4 8,.standard 8 34]

theorem sizes : DenseGkr.plan = products ++ standards ∧ products.length = 20 ∧
    DenseGkr.span products = (270,480) ∧ DenseGkr.span standards = (72,276) ∧
    330+270*24+480 = 7290 := by decide +kernel

def OnlyProducts (ks : List DenseGkr.Kind) := ∀ k ∈ ks, ∃ d, k = .product d

/-- The depth is the number of product steps still to be processed.
An earlier loss is excluded before transporting an incorrect claim.
No conditional distribution on these prefixes is used here. -/
inductive Prior (f g : Nat → L) (h : Hashes) :
    Nat → State → List DenseGkr.Kind → State → Prop where
  | nil {k s} : Prior f g h k s [] s
  | step {a b c k dim ks} :
      runLayer h a (.product dim) = some b →
      (¬ RightAt f g (k+1) a.layer) →
      (¬ ∃ i, Event f g k h a i) →
      Prior f g h k b ks c → Prior f g h (k+1) a (.product dim :: ks) c

theorem prior_run {f g : Nat → L} {h : Hashes} {a b : State} {k : Nat} {ks : List DenseGkr.Kind}
    (q : Prior f g h k a ks b) : ks.foldlM (runLayer h) a = some b := by
  induction q with
  | nil => rfl
  | step r _ _ _ ih => rw [List.foldlM_cons,r]; exact ih

def First (f g : Nat → L) (h : Hashes) (a b : State) (ks : List DenseGkr.Kind) :=
  ∃ pre dim post s t i,
    ks = pre ++ DenseGkr.Kind.product dim :: post ∧
    Prior f g h ks.length a pre s ∧
    (¬ RightAt f g (post.length+1) s.layer) ∧
    runLayer h s (.product dim) = some t ∧
    post.foldlM (runLayer h) t = some b ∧
    Event f g post.length h s i ∧ (∀ j, Event f g post.length h s j → i ≤ j)

theorem first_loss {h : Hashes} {ks : List DenseGkr.Kind} {a b : State} (f g : Nat → L)
    (all : OnlyProducts ks) (ok : ks.foldlM (runLayer h) a = some b)
    (wrong : ¬ RightAt f g ks.length a.layer) :
    First f g h a b ks ∨ (Prior f g h ks.length a ks b ∧ ¬ RightAt f g 0 b.layer) := by
  classical
  induction ks generalizing a with
  | nil =>
    have eq : a = b := Option.some.inj (show some a = some b from ok)
    subst b
    exact .inr ⟨.nil,wrong⟩
  | cons x ks ih =>
    obtain ⟨dim,rfl⟩ := all x List.mem_cons_self
    have tail : OnlyProducts ks := fun _ m => all _ (List.mem_cons_of_mem _ m)
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨t,step,rest⟩ := ok
    by_cases hit : ∃ i, Event f g ks.length h a i
    · exact .inl ⟨[],dim,ks,a,t,Nat.find hit,rfl,.nil,wrong,step,rest,
        Nat.find_spec hit,fun _ h => Nat.find_min' hit h⟩
    have next := (next_or_event f g ks.length step wrong).resolve_left hit
    rcases ih tail rest next with first | ⟨prior,final⟩
    · obtain ⟨pre,d,post,s,r,i,split,q,w,stage,done,e,least⟩ := first
      exact .inl ⟨.product dim :: pre,d,post,s,r,i,congrArg (DenseGkr.Kind.product dim :: ·) split,
        .step step wrong hit q,w,stage,done,e,least⟩
    · exact .inr ⟨.step step wrong hit prior,final⟩

theorem first_position {f g : Nat → L} {h : Hashes} {a b : State}
    (ok : First f g h a b products) :
    ∃ j i s, j < 20 ∧ i < 4+j+2 ∧
      (products.take j).foldlM (runLayer h) a = some s ∧
      s.layer.point.length = 4+j ∧ Event f g (19-j) h s i ∧
      (∀ m, Event f g (19-j) h s m → i ≤ m) := by
  obtain ⟨pre,d,post,s,t,i,split,q,_,step,_,event,least⟩ := ok
  have n := sizes.2.1
  have len := congrArg List.length split
  simp only [List.length_append,List.length_cons,n] at len
  have lt : pre.length < 20 := by omega
  have atPos : products[pre.length]? = some (.product d) := by
    rw [split,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  simp only [products,List.getElem?_map,List.getElem?_range lt,
    Option.map_some,Option.some.injEq,DenseGkr.Kind.product.injEq] at atPos
  have shape := step
  simp only [runLayer,Bind.bind,Option.bind_eq_some_iff,guard,pure] at shape
  obtain ⟨_,test,_⟩ := shape
  split at test <;> try contradiction
  rename_i check
  simp only [Bool.and_eq_true,beq_iff_eq] at check
  have point : s.layer.point.length = 4+pre.length :=
    check.1.trans atPos.symm
  have pos := event_bound event
  rw [point] at pos
  refine ⟨pre.length,i,s,lt,pos,?_,point,?_⟩
  · rw [split,List.take_left]
    exact prior_run q
  · rw [show 19-pre.length = post.length by omega]
    exact ⟨event,least⟩

theorem handoff {f g : Nat → L} {h : Hashes} {a b : State}
    (ok : products.foldlM (runLayer h) a = some b)
    (wrong : ¬ RightAt f g 20 a.layer) :
    First f g h a b products ∨ (Prior f g h 20 a products b ∧ ¬ RightAt f g 0 b.layer) := by
  have all : OnlyProducts products := by
    intro k m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact ⟨_,rfl⟩
  exact first_loss f g all ok wrong


/-- Local indices refer to sumcheck rounds, the split and then batching.
The number of such indices differs from the number of transcript reads. -/
def offset (j : Nat) := j*(j+11)/2

theorem slots : offset 0 = 0 ∧ offset 20 = 310 ∧
    ∀ j : Fin 20, offset (j.val+1) = offset j.val + (4+j.val+2) ∧
      offset (j.val+1) ≤ 310 := by decide +kernel

theorem located {f g : Nat → L} {h : Hashes} {a b : State}
    (ok : First f g h a b products) :
    ∃ j : Fin 20, ∃ i s, offset j.val + i < offset (j.val+1) ∧ offset j.val + i < 310 ∧
      (products.take j.val).foldlM (runLayer h) a = some s ∧
      s.layer.point.length = 4+j.val ∧ Event f g (19-j.val) h s i ∧
      (∀ m, Event f g (19-j.val) h s m → i ≤ m) := by
  obtain ⟨j,i,s,lt,bound,prefixRun,dim,hit,least⟩ := first_position ok
  have size := slots.2.2 ⟨j,lt⟩
  have pos : offset j + i < offset (j+1) := by
    exact lt_of_lt_of_eq (Nat.add_lt_add_left bound _) size.1.symm
  exact ⟨⟨j,lt⟩,i,s,pos,lt_of_lt_of_le pos size.2,prefixRun,dim,hit,least⟩

theorem execution {v : View} {e ref tape calls reads actions : Words} {u : State}
    (ok : DenseWhir.front v e ref tape calls reads actions = some u) :
    ∃ a b lo hi,
      DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
      a.layer = DenseGkr.start v e lo hi ref ∧ tape[136]? = some lo ∧ tape[137]? = some hi ∧
      products.foldlM (runLayer Blake.hashes) a = some b ∧
      b.rest.pos = 7290 ∧ b.rest.tape = tape.drop 7290 ∧ b.rest.calls = calls.drop 3780 ∧
      standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some u := by
  simp only [DenseWhir.front,sizes.1,List.foldlM_append,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,entry,b,prod,tail⟩ := ok
  obtain ⟨lo,hi,_,l,r,_,_,s,pos,words,requests,_⟩ := DenseGkr.checked_front entry
  have checked := DenseWhir.strip prod
  obtain ⟨p,t,c⟩ := DenseGkr.plan_width checked
  rw [sizes.2.2.1,pos] at p
  rw [sizes.2.2.1,words,List.drop_drop] at t
  rw [sizes.2.2.1,requests] at c
  exact ⟨a,b,lo,hi,entry,s,l,r,checked,p,t,c,tail⟩

def reads (d : Masks.Jobs) (tops e : Words) := Weighted.leaf d tops e 6 false
def writes (d : Masks.Jobs) (tops e : Words) := Weighted.leaf d tops e 6 true

theorem start_iff (d : Masks.Jobs) (tops e : Words) (a : Layer) :
    RightAt (reads d tops e) (writes d tops e) 20 a ↔
      Local.correct (Weighted.batch d tops e 6 a.base) [] a.point a.request := by
  have depth : Reduction.depth 6 - 1 = 19 := by decide +kernel
  simp only [RightAt,terms,Weighted.batch,depth,reads,writes]

theorem actual {v : View} {e ref tape calls log actions : Words} {u : State}
    (ok : DenseWhir.front v e ref tape calls log actions = some u) (d : Masks.Jobs) :
    let f := reads d v.tops e
    let g := writes d v.tops e
    ∃ a b,
      DenseGkr.begin? v e ref ⟨0,tape,calls,0,log,actions⟩ = some a ∧
      products.foldlM (runLayer Blake.hashes) a = some b ∧
      b.rest.pos = 7290 ∧ b.rest.tape = tape.drop 7290 ∧ b.rest.calls = calls.drop 3780 ∧
      standards.foldlM (DenseWhir.checkedLayer v.tops e) b = some u ∧
      ((¬ Local.correct (Weighted.batch d v.tops e 6 a.layer.base) [] a.layer.point a.layer.request) →
        First f g Blake.hashes a b products ∨
        (Prior f g Blake.hashes 20 a products b ∧ ¬ RightAt f g 0 b.layer)) := by
  dsimp only
  obtain ⟨a,b,_,_,entry,_,_,_,prod,pos,words,requests,tail⟩ := execution ok
  refine ⟨a,b,entry,prod,pos,words,requests,tail,?_⟩
  exact fun h => handoff prod fun good => h ((start_iff d v.tops e _).mp good)

#print axioms last_split
#print axioms next_iff
#print axioms event_bound
#print axioms next_or_event
#print axioms sizes
#print axioms prior_run
#print axioms first_loss
#print axioms first_position
#print axioms handoff
#print axioms slots
#print axioms located
#print axioms execution
#print axioms start_iff
#print axioms actual
end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseProduct
