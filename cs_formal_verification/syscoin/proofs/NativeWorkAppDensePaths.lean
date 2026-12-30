import NativeWorkAppDenseWhir

/-!
Backward authentication for the uncompressed standalone openings.
At a deferred left child, only the specific entry demanded by the next
query is available. A duplicate leaf skips its path but still has to
match the next opening. The proof uses the cap supplied to each round.
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePaths
open NC4.Sidecar (Words)
open DenseWhir (Round Query Stack Window Context digest path authenticate opens)
attribute [local irreducible] digest

abbrev Leaves := Nat → Words
abbrev Saved := List (Nat × Words)

def node (f : Leaves) : Nat → Nat → Words
  | 0,i => digest (f i)
  | l+1,i => digest (node f l (2*i) ++ node f l (2*i+1))

theorem size (f : Leaves) (l i : Nat) : (node f l i).length = 8 := by
  cases l <;> simp only [node,digest,List.length_ofFn]

attribute [local irreducible] node

def Bound (f : Leaves) (depth : Nat) (cap : Words) :=
  ∀ k, k < 16 → (cap.drop (8*k)).take 8 = node f depth k

def sibling (i : Nat) := if i%2 = 0 then i+1 else i-1

def pair (i : Nat) (v w : Words) := if i%2 == 0 then v ++ w else w ++ v

theorem ordered (f : Leaves) (l i : Nat) :
    digest (pair i (node f l i) (node f l (sibling i))) = node f (l+1) (i/2) := by
  rw [node]
  by_cases h : i%2 = 0
  · simp only [pair,sibling,h,↓reduceIte,beq_self_eq_true,show 2*(i/2) = i by omega]
  · simp only [pair,sibling,beq_eq_false_iff_ne.mpr h,h,↓reduceIte,Bool.false_eq_true,
      show 2*(i/2) = i-1 by omega,show i-1+1 = i by omega]

structure Compression where
  level : Nat
  index : Nat
  current : Words
  other : Words

def Conflict (f : Leaves) (c : Compression) :=
  let ref := pair c.index (node f c.level c.index) (node f c.level (sibling c.index))
  let msg := pair c.index c.current c.other
  msg ≠ ref ∧ digest msg = digest ref

theorem children {f : Leaves} {l i : Nat} {v w : Words} (len : v.length = 8)
    (parent : digest (pair i v w) = node f (l+1) (i/2))
    (clear : ¬ Conflict f ⟨l,i,v,w⟩) :
    v = node f l i ∧ w = node f l (sibling i) := by
  have eq : pair i v w = pair i (node f l i) (node f l (sibling i)) := by
    by_contra diff
    exact clear ⟨diff,parent.trans (ordered f l i).symm⟩
  unfold pair at eq
  split at eq
  · have a : v = node f l i := List.append_inj_left eq (len.trans (size f l i).symm)
    rw [a] at eq
    exact ⟨a,List.append_cancel_left eq⟩
  · have a : v = node f l i := List.append_inj_right' eq (len.trans (size f l i).symm)
    rw [a] at eq
    exact ⟨a,List.append_cancel_right eq⟩

def defer (multi : Bool) (next : Option Nat) (l i : Nat) :=
  i%2 = 0 && multi && next.map (fun q => q/2^l) == some (i+1)

def reuse (multi : Bool) (l i : Nat) (s : Stack) :=
  i%2 == 1 && multi && s.saved.head?.map Prod.fst == some l

def read (multi : Bool) (l i : Nat) (s : Stack) : Option (Words × Stack) := do
  if reuse multi l i s then
    let (_,v)::vs := s.saved | none
    pure (v,{s with saved := vs})
  else
    let v := s.c.tape.take 8
    guard (v.length == 8)
    pure (v,{s with c := s.c.skip 8})

theorem recurse (cap : Words) (multi : Bool) (next : Option Nat) (n l i : Nat)
    (d : Words) (s : Stack) :
    path cap multi next (n+1) l i d s =
      if defer multi next l i then some {s with saved := (l,d) :: s.saved}
      else (read multi l i s).bind fun r =>
        path cap multi next n (l+1) (i/2) (digest (pair i d r.1)) r.2 := by
  rw [path]
  by_cases save : defer multi next l i = true
  · unfold defer at save
    simp only [defer,save,↓reduceIte]
    rfl
  · by_cases pop : reuse multi l i s = true
    · unfold defer at save
      unfold reuse at pop
      simp only [read,reuse,defer,save,pop,↓reduceIte]
      cases s.saved <;> simp only [Bind.bind,pure,Option.bind,pair]
      split_ifs <;> rfl
    · unfold defer at save
      unfold reuse at pop
      simp only [read,reuse,defer,save,pop,guard,Bind.bind,pure,Option.bind,pair]
      split_ifs <;> rfl

/-- Only actual parent evaluations of this occurrence count. A deferred
step does not hash the sibling. -/
def Uses (multi : Bool) (next : Option Nat) :
    Nat → Nat → Nat → Words → Stack → Compression → Prop
  | 0,_,_,_,_,_ => False
  | n+1,l,i,d,s,c =>
    defer multi next l i = false ∧ ∃ w t, read multi l i s = some (w,t) ∧
      (c = ⟨l,i,d,w⟩ ∨ Uses multi next n (l+1) (i/2) (digest (pair i d w)) t c)


private def Demand (f : Leaves) (depth i l : Nat) : Saved → Prop
  | [] => True
  | (k,v)::xs => l ≤ k → k < depth → i/2^k % 2 = 1 →
      v = node f k (i/2^k - 1) ∧ Demand f depth i (k+1) xs

variable {f : Leaves} {depth i j l n : Nat} {xs : Saved} {multi : Bool}
  {s t : Stack} {v w cap : Words} {next : Option Nat}

theorem above (eq : i/2^l = j/2^l) {k : Nat} (le : l ≤ k) : i/2^k = j/2^k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,eq]

private theorem transfer (eq : i/2^l = j/2^l) (ok : Demand f depth j l xs) :
    Demand f depth i l xs := by
  induction xs generalizing l with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨k,d⟩ := x
    intro lo hi right
    have same := above eq lo
    rw [same] at right ⊢
    obtain ⟨a,b⟩ := ok lo hi right
    exact ⟨a,ih (above same (Nat.le_succ _)) b⟩

private theorem previous (no : ¬ (i/2^l % 2 = 1 ∧ xs.head?.map Prod.fst = some l))
    (ok : Demand f depth i (l+1) xs) : Demand f depth i l xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨k,d⟩ := x
    intro lo hi right
    have ne : k ≠ l := fun h => no ⟨h ▸ right,congrArg some h⟩
    exact ok (by omega) hi right

private theorem read_back (h : read multi l (i/2^l) s = some (w,t))
    (eq : w = node f l (sibling (i/2^l)))
    (after : multi = true → Demand f depth i (l+1) t.saved)
    (enabled : multi = true) : Demand f depth i l s.saved := by
  unfold read at h
  split at h
  · rename_i pop
    simp only [reuse,Bool.and_eq_true,beq_iff_eq] at pop
    split at h
    · rename_i k d tail shape
      cases Option.some.inj h
      rw [shape] at pop
      have level : k = l := Option.some.inj pop.2
      subst k
      rw [shape]
      intro _ _ right
      rw [sibling,ite_eq_right (by omega)] at eq
      exact ⟨eq,after enabled⟩
    · contradiction
  · rename_i pop
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,eq⟩ := h
    cases eq
    refine previous ?_ (after enabled)
    rintro ⟨side,top⟩
    exact pop (by simp [reuse,side,enabled,top])

private theorem pushed (future : defer multi next l (i/2^l) = true)
    (level : l < depth)
    (post : ∀ j, next = some j → multi = true → Demand f depth j 0 ((l,v)::xs)) :
    v = node f l (i/2^l) ∧ Demand f depth i l xs := by
  simp only [defer,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Option.map_eq_some_iff] at future
  obtain ⟨⟨even,on⟩,j,key,step⟩ := future
  have high : i/2^(l+1) = j/2^(l+1) := by
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    omega
  obtain ⟨h,tail⟩ := post j key on (Nat.zero_le l) level (by omega)
  rw [step,Nat.add_sub_cancel] at h
  exact ⟨h,previous (fun eq => by have := eq.1; omega) (transfer high tail)⟩


private theorem back (bound : Bound f depth cap) (height : l+n = depth)
    (len : v.length = 8)
    (ok : path cap multi next n l (i/2^l) v s = some t)
    (post : ∀ j, next = some j → multi = true → Demand f depth j 0 t.saved)
    (clear : ∀ c, Uses multi next n l (i/2^l) v s c → ¬ Conflict f c) :
    v = node f l (i/2^l) ∧ (multi = true → Demand f depth i l s.saved) := by
  induction n generalizing l s v with
  | zero =>
    rw [path] at ok
    split at ok <;> try contradiction
    rename_i test
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    rw [Nat.add_zero] at height
    subst depth
    refine ⟨test.2.symm.trans (bound _ test.1),?_⟩
    intro _
    cases s.saved with
    | nil => trivial
    | cons x xs =>
      obtain ⟨_,_⟩ := x
      intro lo hi
      omega
  | succ n ih =>
    rw [recurse] at ok
    split at ok
    · rename_i save
      cases ok
      have result := pushed (f := f) save (by omega : l < depth) post
      exact ⟨result.1,fun _ => result.2⟩
    · rename_i no
      have pass := Bool.eq_false_iff.mpr no
      obtain ⟨⟨w,u⟩,rs,nextStep⟩ := Option.bind_eq_some_iff.mp ok
      let parent := digest (pair (i/2^l) v w)
      have up : i/2^l/2 = i/2^(l+1) := by rw [pow_succ,Nat.div_div_eq_div_mul]
      have step : path cap multi next n (l+1) (i/2^l/2) parent u = some t := nextStep
      have safe (c : Compression) (used : Uses multi next n (l+1) (i/2^l/2) parent u c) :
          ¬ Conflict f c := clear c ⟨pass,w,u,rs,.inr used⟩
      rw [up] at step safe
      obtain ⟨eq,tail⟩ := ih (v := parent) (by omega)
        (by simp only [parent,digest,List.length_ofFn]) step safe
      rw [← up] at eq
      obtain ⟨a,b⟩ := children (f := f) len eq (clear _ ⟨pass,w,u,rs,.inl rfl⟩)
      exact ⟨a,read_back rs b tail⟩

private def Ready (f : Leaves) (r : Round) (i : Nat) (s : Stack) :=
  (decide (r.queries ≥ 32) = true → Demand f (r.width-4) i 0 s.saved) ∧
  ∀ cached, s.duplicate = some cached → cached = (i,node f 0 i)

def length (r : Round) := if r.folds = 1 then 64 else 6*2^r.folds

def Fault (f : Leaves) (r : Round) (i : Nat) (next : Option Nat) (s : Stack) (data : Words) :=
  let multi := decide (r.queries ≥ 32)
  let entry : Stack := ⟨s.c.skip (length r),s.saved,none⟩
  (data ≠ f i ∧ digest data = digest (f i)) ∨
    (¬(multi = true ∧ next = some i) ∧
      ∃ c, Uses multi next (r.width-4) 0 i (digest data) entry c ∧ Conflict f c)

private theorem auth_back {r : Round} {data : Words} (bound : Bound f (r.width-4) cap)
    (ok : authenticate r cap i next s = some (data,t))
    (post : ∀ j, next = some j → Ready f r j t)
    (clear : ¬ Fault f r i next s data) :
    data = f i ∧ Ready f r i s := by
  let multi := decide (r.queries ≥ 32)
  let entry : Stack := ⟨s.c.skip (length r),s.saved,none⟩
  have good (eq : digest data = node f 0 i) (keep : multi = true → Demand f (r.width-4) i 0 s.saved)
      (cache : ∀ z, s.duplicate = some z → z = (i,digest data)) :
      data = f i ∧ Ready f r i s := by
    refine ⟨?_,keep,fun z h => (cache z h).trans (by rw [eq])⟩
    by_contra diff
    apply clear
    left
    exact ⟨diff,eq.trans (by rw [node])⟩
  simp only [authenticate,guard,Bind.bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,rest⟩ := ok
  have cache : ∀ z, s.duplicate = some z →
      z = (i,digest (s.c.tape.take (length r))) := by
    intro z key
    simp only [key,Option.bind_eq_some_iff] at rest
    obtain ⟨_,test,_⟩ := rest
    by_contra different
    unfold length at different
    rw [ite_eq_right (fun eq => different (beq_iff_eq.mp eq))] at test
    contradiction
  cases h : s.duplicate <;> simp only [h,Option.bind_eq_some_iff] at rest
  case' some z => obtain ⟨_,_,rest⟩ := rest
  all_goals
    split at rest
    · rename_i rep
      simp only [Bool.and_eq_true,beq_iff_eq] at rep
      cases rest
      obtain ⟨need,seen⟩ := post i rep.2
      exact good (Prod.mk.inj (seen _ rfl)).2 need cache
    · rename_i no
      obtain ⟨u,step,result⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨label,endState⟩ := Prod.mk.inj (Option.some.inj result)
      subst u
      change s.c.tape.take (length r) = data at label
      rw [label] at cache
      change path cap multi next (r.width-4) 0 i
        (digest (s.c.tape.take (length r))) entry = some t at step
      rw [label] at step
      have safe (c : Compression) (hit : Uses multi next (r.width-4) 0 (i/2^0)
          (digest data) entry c) : ¬ Conflict f c := by
        intro conflict
        refine clear (.inr ⟨fun h => no ?_,c,?_,conflict⟩)
        · simp only [Bool.and_eq_true,beq_iff_eq]; exact h
        · simpa only [pow_zero,Nat.div_one] using hit
      have call : path cap multi next (r.width-4) 0 (i/2^0) (digest data) entry = some t := by
        rw [pow_zero,Nat.div_one]
        exact step
      obtain ⟨eq,keep⟩ := back bound (Nat.zero_add _) (by simp only [digest,List.length_ofFn])
        call (fun j h => (post j h).1) safe
      rw [pow_zero,Nat.div_one] at eq
      exact good eq keep cache


structure Hit where
  q : Query
  before : Stack
  next : Option Nat
  data : Words
  after : Stack

def Hit.checked (c : Context) (h : Hit) :=
  authenticate c.r c.cap h.q.tree h.next h.before = some (h.data,h.after)

def Hit.bad (c : Context) (f : Leaves) (h : Hit) :=
  Fault f c.r h.q.tree h.next h.before h.data

/-- This history is a projection of a successful run. In particular
the next tree address is taken from the live suffix, not a caller hint. -/
inductive History (c : Context) :
    List Query → Stack → Stack → List Hit → Prop where
  | nil {s : Stack} : History c [] s s []
  | cons {s u t : Stack} {q : Query} {qs : List Query} {data : Words} {hs : List Hit} :
    authenticate c.r c.cap q.tree (qs.head?.map Query.tree) s = some (data,u) →
    History c qs u t hs →
    History c (q::qs) s t (⟨q,s,qs.head?.map Query.tree,data,u⟩ :: hs)

variable {c : Context} {qs : List Query} {hs : List Hit} {a b : Window}

theorem project (ok : opens c qs a = some b) : ∃ hs, History c qs a.stack b.stack hs := by
  induction qs generalizing a with
  | nil =>
    simp only [opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    exact ⟨[],.nil⟩
  | cons q qs ih =>
    simp only [opens,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨data,u⟩,read,step⟩ := ok
    cases h : c.finalCoeffs <;> simp only [h,Option.bind_eq_some_iff] at step
    all_goals
      obtain ⟨_,_,_,eq,rest⟩ := step
      cases eq
      obtain ⟨tail,history⟩ := ih rest
      exact ⟨_,.cons read history⟩

theorem queries (run : History c qs s t hs) :
    hs.map Hit.q = qs ∧ ∀ x ∈ hs, Hit.checked c x := by
  induction run with
  | nil => simp
  | cons read _ ih =>
    refine ⟨by rw [List.map_cons,ih.1],?_⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact read
    · exact ih.2 x tail

theorem unique {t' : Stack} {hs' : List Hit}
    (one : History c qs s t hs) (two : History c qs s t' hs') : t = t' ∧ hs = hs' := by
  induction one generalizing hs' with
  | nil => cases two; exact ⟨rfl,rfl⟩
  | cons step _ ih =>
    cases two with
    | cons next tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (step.symm.trans next))
      obtain ⟨eq,rfl⟩ := ih tail
      exact ⟨eq,rfl⟩

private theorem history_back (bound : Bound f (c.r.width-4) c.cap) (run : History c qs s t hs)
    (clear : ∀ x ∈ hs, ¬ Hit.bad c f x) :
    (∀ j, qs.head?.map Query.tree = some j → Ready f c.r j s) ∧
      ∀ x ∈ hs, x.data = f x.q.tree := by
  induction run with
  | nil => simp
  | @cons s u t q qs data hs read _ ih =>
    obtain ⟨post,other⟩ := ih (fun x h => clear x (List.mem_cons_of_mem _ h))
    obtain ⟨eq,pre⟩ := auth_back bound read post (clear _ List.mem_cons_self)
    constructor
    · intro j same
      cases Option.some.inj (show some q.tree = some j from same)
      exact pre
    · intro x hit
      rcases List.mem_cons.mp hit with rfl | tail
      · exact eq
      · exact other x tail

theorem agreement (bound : Bound f (c.r.width-4) c.cap) (run : History c qs s t hs) :
    (∀ x ∈ hs, x.data = f x.q.tree) ∨ ∃ x ∈ hs, Hit.bad c f x := by
  by_cases bad : ∃ x ∈ hs, Hit.bad c f x
  · exact .inr bad
  · exact .inl (history_back bound run (fun x mem h => bad ⟨x,mem,h⟩)).2

theorem occurrence {raw : Words} (run : History c (DenseWhir.ordered c.r raw) s t hs) :
    (hs.map fun x => x.q.input).Perm (List.range c.r.queries) ∧
    hs.length = c.r.queries ∧
    (hs.map fun x => x.q.input).Nodup ∧
    ∀ x ∈ hs, Hit.checked c x ∧ x.q.index = DenseWhir.query c.r raw x.q.input ∧
      x.q.tree = DenseWhir.tree c.r x.q.index := by
  obtain ⟨order,valid⟩ := queries run
  have perm := DenseWhir.order_preserved c.r raw
  rw [← order,List.map_map] at perm
  have n := perm.length_eq
  rw [List.length_map,List.length_range] at n
  refine ⟨perm,n,perm.nodup_iff.mpr List.nodup_range,?_⟩
  intro x hit
  have mem := List.mem_map_of_mem (f := Hit.q) hit
  rw [order,DenseWhir.ordered] at mem
  have source := (List.mergeSort_perm _ _).mem_iff.mp mem
  obtain ⟨j,_,eq⟩ := List.mem_map.mp source
  refine ⟨valid x hit,?_⟩
  rw [← eq]
  exact ⟨rfl,rfl⟩


open RetainedEpilogue.Unified
open DenseWhir (Fold)

structure Batch where
  ctx : Context
  raw : Words
  start : Window
  finish : Window
  hits : List Hit

def Recorded (b : Batch) :=
  opens b.ctx (DenseWhir.ordered b.ctx.r b.raw) b.start = some b.finish ∧
  History b.ctx (DenseWhir.ordered b.ctx.r b.raw) b.start.stack b.finish.stack b.hits

/-- Fix the source state of the draw and the cursor at which the paths
begin. Internal rounds first draw one more batching field. -/
def Draw (r : Round) (p : Fold) (b : Batch) :=
  ∃ s t, DenseWhir.gate s r.queryBits r.blocks = some (b.raw,t) ∧
  if r.oodBits = 0 then
    (∃ data, DenseWhir.commit p.s 12 true = some (data,s) ∧
      b.ctx.finalCoeffs = some (Ext.group 2 data)) ∧ b.start.stack.c = t.c
  else
    ∃ cap u outside z data delta a,
      DenseWhir.commit p.s 128 false = some (cap,u) ∧
      DenseWhir.gate u r.oodBits 1 = some (outside,z) ∧
      DenseWhir.commit z 6 true = some (data,s) ∧
      DenseWhir.fresh t = some (delta,a) ∧
      b.start.stack.c = a.c ∧ b.ctx.finalCoeffs = none ∧
      b.ctx.weights = ((Whir.powers delta (r.queries+2)).drop 2).toArray

def AtRound (r : Round) (a z : Fold) (b : Batch) :=
  DenseWhir.round a r = some z ∧
  b.ctx.r = r ∧ b.ctx.cap = a.cap ∧ b.ctx.gamma = a.gamma ∧
  b.start.stack.saved = [] ∧ b.start.stack.duplicate = none ∧
  z.s.c = b.finish.stack.c ∧ Recorded b ∧
  ∃ p, (List.range r.folds).foldlM (fun u _ => DenseWhir.foldOne r.foldBits u)
    (a,[]) = some (p,b.ctx.alphas) ∧ Draw r p b

theorem retained {a z : Fold} {as bs : List Ext.Elem} {steps : List Nat} {bits : Nat}
    (ok : steps.foldlM (fun u _ => DenseWhir.foldOne bits u) (a,as) = some (z,bs)) :
    z.cap = a.cap ∧ z.gamma = a.gamma ∧ bs.length = as.length + steps.length := by
  induction steps generalizing a as with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (show some (a,as) = some (z,bs) from ok))
    exact ⟨rfl,rfl,rfl⟩
  | cons i steps ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨u,us⟩,step,tail⟩ := ok
    simp only [DenseWhir.foldOne,Bind.bind,pure] at step
    split at step <;> try contradiction
    obtain ⟨⟨_,_,_⟩,_,result⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
    obtain ⟨cap,gamma,n⟩ := ih tail
    refine ⟨cap,gamma,?_⟩
    rw [n,List.length_append,List.length_singleton,List.length_cons]; omega

theorem batch {r : Round} {a z : Fold} (ok : DenseWhir.round a r = some z) :
    ∃ b, AtRound r a z b := by
  have steps := ok
  simp only [DenseWhir.round,Bind.bind,Option.bind_eq_some_iff] at steps
  obtain ⟨⟨p,alphas⟩,first,tail⟩ := steps
  obtain ⟨cap,gamma,_⟩ := retained first
  split at tail
  · rename_i last
    obtain ⟨data,s,raw,t,_,w,commit,gate,opened,_,_,_,cursor⟩ := DenseWhir.fold_equation tail
    obtain ⟨hs,history⟩ := project opened
    refine ⟨⟨_,raw,_,w,hs⟩,ok,rfl,cap,gamma,rfl,rfl,cursor,⟨opened,history⟩,
      p,first,s,t,gate,?_⟩
    rw [ite_eq_left last]
    exact ⟨⟨data,commit,rfl⟩,rfl⟩
  · rename_i more
    simp only [DenseWhir.update,Bind.bind,pure,Option.bind_eq_some_iff] at tail
    obtain ⟨⟨m,u⟩,head,⟨outside,v⟩,draw,⟨d,s⟩,value,⟨raw,t⟩,gate,⟨delta,y⟩,fresh,w,opened,eq⟩ := tail
    cases eq
    obtain ⟨hs,history⟩ := project opened
    refine ⟨⟨_,raw,_,w,hs⟩,ok,rfl,cap,gamma,rfl,rfl,rfl,⟨opened,history⟩,
      p,first,s,t,gate,?_⟩
    rw [ite_eq_right more]
    exact ⟨m,u,outside,v,d,delta,y,head,draw,value,fresh,rfl,rfl,rfl⟩


inductive Sequence : Fold → List Round → Fold → List Batch → Prop where
  | nil {a : Fold} : Sequence a [] a []
  | cons {a u z : Fold} {r : Round} {rs : List Round} {b : Batch} {bs : List Batch} : AtRound r a u b → Sequence u rs z bs →
      Sequence a (r :: rs) z (b :: bs)

theorem sequence {rs : List Round} {a z : Fold}
    (ok : rs.foldlM DenseWhir.round a = some z) :
    ∃ bs, Sequence a rs z bs := by
  induction rs generalizing a with
  | nil =>
    have eq : a = z := Option.some.inj (show some a = some z from ok)
    subst z
    exact ⟨[],.nil⟩
  | cons r rs ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨u,x,y⟩ := ok
    obtain ⟨b,h⟩ := batch x
    obtain ⟨bs,t⟩ := ih y
    exact ⟨_,.cons h t⟩

theorem inventory {a z : Fold} {rs : List Round} {bs : List Batch}
    (trace : Sequence a rs z bs) :
    bs.map (fun b => b.ctx.r) = rs ∧
    bs.map (fun b => b.hits.length) = rs.map Round.queries ∧
    ∀ b ∈ bs, Recorded b := by
  induction trace with
  | nil => simp
  | @cons a u z r rs b bs run _ ih =>
    obtain ⟨_,round,_,_,_,_,_,rec',_⟩ := run
    obtain ⟨_,n,_⟩ := occurrence rec'.2
    rw [round] at n
    refine ⟨by rw [List.map_cons,round,ih.1],by rw [List.map_cons,List.map_cons,n,ih.2.1],?_⟩
    intro x hit
    rcases List.mem_cons.mp hit with rfl | m
    · exact rec'
    · exact ih.2.2 x m

def Certified (b : Batch) :=
  (b.hits.map fun x => x.q.input).Perm (List.range b.ctx.r.queries) ∧
  (b.hits.map fun x => x.q.input).Nodup ∧
  (∀ x ∈ b.hits, Hit.checked b.ctx x ∧ x.q.index = DenseWhir.query b.ctx.r b.raw x.q.input ∧
    x.q.tree = DenseWhir.tree b.ctx.r x.q.index) ∧
  ∀ f, Bound f (b.ctx.r.width-4) b.ctx.cap →
    (∀ x ∈ b.hits, x.data = f x.q.tree) ∨ ∃ x ∈ b.hits, Hit.bad b.ctx f x

theorem certificate {b : Batch} (rec' : Recorded b) : Certified b := by
  obtain ⟨perm,_,nodup,checks⟩ := occurrence rec'.2
  exact ⟨perm,nodup,checks,fun _ bound => agreement bound rec'.2⟩

/-- The six histories retain the actual search draws and the successor
on each path. Equal tree addresses can occur at distinct input indices. -/
theorem all_six {v : View} {e frame tape calls log actions : Words} {u : Fold}
    (ok : DenseWhir.replay v e frame tape calls log actions = some u) :
    ∃ g lo hi a bs,
      DenseWhir.front v e frame tape calls log actions = some g ∧
      tape[136]? = some lo ∧ tape[137]? = some hi ∧
      DenseWhir.begin? v e lo hi g = some a ∧ a.cap = v.init ∧
      Sequence a DenseWhir.schedule u bs ∧
      bs.map (fun b => b.ctx.r) = DenseWhir.schedule ∧
      bs.map (fun b => b.hits.length) = [328,150,38,30,25,23] ∧
      (bs.flatMap Batch.hits).length = 594 ∧ ∀ b ∈ bs, Certified b := by
  simp only [DenseWhir.replay,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨g,front,lo,left,hi,right,a,entry,tail⟩ := ok
  obtain ⟨bs,history⟩ := sequence tail
  obtain ⟨schedule,counts,all⟩ := inventory history
  refine ⟨g,lo,hi,a,bs,front,left,right,entry,?_,history,schedule,counts,?_,
    fun b mem => certificate (all b mem)⟩
  · simp only [DenseWhir.begin?,Bind.bind,pure,Option.bind_eq_some_iff] at entry
    obtain ⟨_,_,⟨_,_⟩,_,eq⟩ := entry
    cases eq
    rfl
  · rw [List.length_flatMap]
    change (bs.map (fun b => b.hits.length)).sum = 594
    rw [counts]
    exact DenseWhir.sizes.2.2.2.1

#print axioms size
#print axioms ordered
#print axioms children
#print axioms recurse
#print axioms above
#print axioms project
#print axioms queries
#print axioms unique
#print axioms agreement
#print axioms occurrence
#print axioms retained
#print axioms batch
#print axioms sequence
#print axioms inventory
#print axioms certificate
#print axioms all_six
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DensePaths
