import NativeWorkAppDenseGkr
import NativeWorkWidths
import NativeWhirValues

/-!
Uncompressed standalone WHIR verification on explicit proof words.
Only the GKR state and original memory cap cross this boundary.
The verifier reads commitments and draws from the two separate logs
at the same chronological cursor as the production recorder.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWhir
open RetainedEpilogue RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open DenseGkr (Cursor fields)
open Ext (Elem add sub mul get dot one zero equal)
open CPU.Bridge.Sequence
open Observed (StartRow Event)
attribute [local irreducible] Blake.hashes Statement.hash

structure Round where
  folds : Nat
  foldBits : Nat
  oodBits : Nat
  queryBits : Nat
  queries : Nat
  width : Nat
  cosetBits : Nat
  blocks : Nat
  domainLog : Nat

def schedule : List Round :=
  [⟨1,7,11,21,328,24,1,31,25⟩,⟨5,19,10,18,150,20,2,12,25⟩,
   ⟨5,19,8,17,38,21,8,4,26⟩,⟨5,19,7,17,30,18,10,3,23⟩,
   ⟨4,19,5,17,25,16,12,2,20⟩,⟨3,19,0,17,23,14,13,2,17⟩]

def Round.bits (r : Round) := List.replicate r.folds r.foldBits ++
  (if r.oodBits = 0 then [] else [r.oodBits]) ++ [r.queryBits]

def widths := 0 :: 11 :: schedule.flatMap Round.bits

theorem sizes : widths = 0 :: CPU.Widths.ff09 .inits_and_teardowns ∧
    widths.length = 36 ∧ (schedule.map Round.folds).sum = 23 ∧
    (schedule.map Round.queries).sum = 594 ∧
    schedule.all (fun r => decide (32 + r.width*r.queries ≤ 256*r.blocks ∧
      r.width ≤ 32 ∧ r.width+ r.folds = r.domainLog ∧ r.domainLog ≤ 26 ∧
      r.width ≥ r.cosetBits ∧ r.width ≥ 4)) = true := by decide +kernel

structure Work where
  pre : Words
  lo : Word
  hi : Word
  bits : Nat
  deriving DecidableEq

structure State where
  seed : Seed
  c : Cursor
  history : List Work

def commit (s : State) (n : Nat) (reduced : Bool) : Option (Words × State) := do
  let xs := s.c.tape.take n
  guard (xs.length == n && (!reduced || xs.all canonical))
  let c ← s.c.absorb s.seed xs [] 0
  return (xs,⟨Blake.hashes.chain s.seed xs,c.skip n,s.history⟩)

def gate (s : State) (bits blocks : Nat) : Option (Words × State) := do
  let lo :: hi :: _ := s.c.tape | none
  let d := Statement.workSeed s.seed lo hi
  guard (HashRead.passes (d 0) bits)
  let ch := Gkr.draw Blake.hashes d blocks
  let key := List.ofFn s.seed
  let rd := [0] ++ key ++ [lo,hi,BitVec.ofNat 32 bits] ++ List.ofFn d ++ VerifierReads.raw blocks ch.1
  guard (s.c.reads.take rd.length == rd)
  let c := {s.c.skip 2 with reads := s.c.reads.drop rd.length, prior := s.c.prior+1+blocks}
  return (ch.1,⟨ch.2,c,⟨key,lo,hi,bits⟩::s.history⟩)

def fresh (s : State) : Option (Elem × State) := do
  let next := Blake.hashes.hash (List.ofFn s.seed)
  let a := [2,BitVec.ofNat 32 s.c.prior,8] ++ List.ofFn s.seed ++ List.ofFn next
  let rd := VerifierReads.raw 1 (List.ofFn next)
  guard (s.c.actions.take 19 == a && s.c.reads.take 11 == rd)
  let c := {s.c with actions := s.c.actions.drop 19, reads := s.c.reads.drop 11, prior := s.c.prior+1}
  return (get ((List.ofFn next).map reduceRaw) 0,⟨next,c,s.history⟩)

def field (raw : Words) := get ((raw.drop 1).map reduceRaw) 0

def record (n : Nat) (claim : Elem) : Words :=
  [BitVec.ofNat 32 n,0] ++ Ext.toList claim ++ List.replicate 6 0

def endpoints (xs : Words) := add (get xs 0) (add (add (get xs 0) (get xs 1)) (get xs 2))

def quadratic (bits : Nat) (s : State) (q : Elem) : Option (State × Elem × Elem) := do
  guard (s.c.pos < 2^32 && s.c.calls.take 14 == record s.c.pos q)
  let (xs,t) ← commit s 18 true
  guard (equal q (endpoints xs))
  let (raw,u) ← gate t bits 1
  let alpha := field raw
  let c := {u.c with calls := s.c.calls.drop 14}
  return ({u with c}, Ext.horner (Ext.group 3 xs) alpha, alpha)

/-- Bits start immediately after the work word and may straddle two words. -/
def query (r : Round) (raw : Words) (i : Nat) :=
  let j := i*r.width
  let lo := (atWord raw (1+j/32)).toNat
  let hi := (atWord raw (2+j/32)).toNat
  ((lo + hi*2^32) / 2^(j%32)) % 2^r.width

def revBits : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => (n%2)*2^k + revBits k (n/2)

def tree (r : Round) (i : Nat) :=
  revBits r.cosetBits i * 2^(r.width-r.cosetBits) + i / 2^r.cosetBits

structure Query where
  tree : Nat
  index : Nat
  input : Nat
  deriving DecidableEq

def ordered (r : Round) (raw : Words) : List Query :=
  let original := (List.range r.queries).map fun j =>
    let i := query r raw j
    Query.mk (tree r i) i j
  original.mergeSort (fun a b => decide (a.tree < b.tree ∨ (a.tree = b.tree ∧ a.input ≤ b.input)))

structure Stack where
  c : Cursor
  saved : List (Nat × Words) := []
  duplicate : Option (Nat × Words) := none

def digest (xs : Words) := List.ofFn (Blake.hashes.hash xs)

def path (cap : Words) (multi : Bool) (next : Option Nat) :
    Nat → Nat → Nat → Words → Stack → Option Stack
  | 0,_,i,d,s => if i < 16 && (cap.drop (8*i)).take 8 == d then some s else none
  | n+1,l,i,d,s => do
    if i%2 = 0 && multi && next.map (fun q => q/2^l) == some (i+1) then
      return {s with saved := (l,d) :: s.saved}
    let (other,t) ← if i%2 == 1 && multi && s.saved.head?.map Prod.fst == some l then do
        let (_,v)::vs := s.saved | none
        pure (v,{s with saved := vs})
      else do
        let v := s.c.tape.take 8
        guard (v.length == 8)
        pure (v,{s with c := s.c.skip 8})
    let parent := if i%2 == 0 then digest (d ++ other) else digest (other ++ d)
    path cap multi next n (l+1) (i/2) parent t

def authenticate (r : Round) (cap : Words) (i : Nat) (next : Option Nat)
    (s : Stack) : Option (Words × Stack) := do
  let len := if r.folds = 1 then 64 else 6*2^r.folds
  let data := s.c.tape.take len
  guard (fields data len && i < 2^r.width)
  let d := digest data
  let multi := r.queries ≥ 32
  let t : Stack := ⟨s.c.skip len,s.saved,none⟩
  if let some cached := s.duplicate then guard (cached == (i,d))
  if multi && next == some i then return (data,{t with duplicate := some (i,d)})
  let u ← path cap multi next (r.width-4) 0 i d t
  return (data,u)

/-- Each prior opening contributes its own evolving point and weight.
Keeping duplicates is essential for the final constraint. -/
structure Term where
  base : Elem
  coeff : Elem

structure Fold where
  s : State
  claim : Elem
  z : List Elem
  scale : Elem
  entries : List Term
  cap : Words
  gamma : List Elem

def advance (alpha : Elem) (t : Term) : Term :=
  ⟨mul t.base t.base,mul t.coeff (Gkr.equalityFactor t.base alpha)⟩

def foldOne (bits : Nat) (acc : Fold × List Elem) : Option (Fold × List Elem) := do
  let (f,as) := acc
  let z :: zs := f.z | none
  let (s,q,r) ← quadratic bits f.s f.claim
  let g := {f with s, claim := q, z := zs, scale := mul f.scale (Gkr.equalityFactor z r),
                    entries := f.entries.map (advance r)}
  return (g,as ++ [r])

def tensor (alphas : List Elem) :=
  alphas.foldl (fun ws a => ws ++ ws.map (fun w => mul w a)) [Ext.one]

def power (r : Round) (index : Nat) :=
  Whir.ofNat (Whir.powBase Whir.generator (2^(26-r.domainLog+r.folds)*index))

def baseFold (gamma : List Elem) (alpha : Elem) (i : Nat) (xs : Words) :=
  let lane := fun j => dot gamma ((List.range 32).map fun k => Whir.embed (atWord xs (2*k+j)))
  let a := lane 0
  let b := lane 1
  let ratio := mul alpha (Whir.ofNat (Whir.powBase Whir.generatorInv (2*i)))
  mul (add (add a b) (mul (sub a b) ratio)) Whir.half

structure Window where
  stack : Stack
  correction : Elem
  entries : List Term

structure Context where
  r : Round
  cap : Words
  gamma : List Elem
  alphas : List Elem
  monomials : List Elem
  weights : Array Elem
  finalCoeffs : Option (List Elem)

def opens (ctx : Context) : List Query → Window → Option Window
  | [],acc => do
    guard (acc.stack.saved.isEmpty && acc.stack.duplicate.isNone)
    return acc
  | q::qs,acc => do
    let (data,st) ← authenticate ctx.r ctx.cap q.tree (qs.head?.map Query.tree) acc.stack
    let folded := if ctx.r.folds = 1 then
        baseFold ctx.gamma (ctx.alphas.headD zero) q.index data
      else dot (Ext.group (2^ctx.r.folds) data) ctx.monomials
    let t := power ctx.r q.index
    let next ← match ctx.finalCoeffs with
      | some cs => do
        guard (equal (Ext.horner cs t) folded)
        pure {acc with stack := st}
      | none => do
        let coeff ← ctx.weights[q.input]?
        pure (Window.mk st (add acc.correction (mul folded coeff)) (⟨t,coeff⟩::acc.entries))
    opens ctx qs next

def update (r : Round) (f : Fold) (alphas : List Elem) : Option Fold := do
  let (cap,u) ← commit f.s 128 false
  let (outside,t) ← gate u r.oodBits 1
  let (value,v) ← commit t 6 true
  let (raw,x) ← gate v r.queryBits r.blocks
  let (delta,s) ← fresh x
  let weights := ((Whir.powers delta (r.queries+2)).drop 2).toArray
  let ctx := Context.mk r f.cap f.gamma alphas (tensor alphas) weights none
  let start : Window := ⟨{c := s.c},mul (get value 0) delta,⟨field outside,delta⟩::f.entries⟩
  let w ← opens ctx (ordered r raw) start
  return {f with s := {s with c := w.stack.c}, claim := add f.claim w.correction,
                 entries := w.entries,cap}

def expected (z scale : Elem) (entries : List Term) (coeff : List Elem) :=
  entries.foldl (fun a t => add a (mul (Ext.horner coeff t.base) t.coeff))
    (mul (Ext.horner coeff z) scale)

def finish (r : Round) (f : Fold) (alphas : List Elem) : Option Fold := do
  let (xs,u) ← commit f.s 12 true
  let (raw,s) ← gate u r.queryBits r.blocks
  let coeff := Ext.group 2 xs
  let ctx := Context.mk r f.cap f.gamma alphas (tensor alphas) #[] (some coeff)
  let w ← opens ctx (ordered r raw) ⟨{c := s.c},zero,[]⟩
  let [z] := f.z | none
  guard (f.entries.length == 576 && equal (expected z f.scale f.entries coeff) f.claim)
  return {f with s := {s with c := w.stack.c}}

def round (f : Fold) (r : Round) : Option Fold := do
  let (g,as) ← (List.range r.folds).foldlM (fun u _ => foldOne r.foldBits u) (f,[])
  if r.oodBits = 0 then finish r g as else update r g as

def begin? (v : View) (e : Words) (lo hi : Word) (g : DenseGkr.State) : Option Fold := do
  guard (g.rest.pos == 9294 && g.rest.prior == 50 && g.layer.claims.length == 34 &&
    g.layer.point.length == 24)
  let key := List.ofFn (DenseGkr.incoming v e)
  let (gamma,s) ← gate ⟨g.layer.seed,g.rest,[⟨key,lo,hi,0⟩]⟩ 11 1
  let p := Whir.powers (field gamma) 32
  return ⟨s,dot (g.layer.claims.take 32) p,g.layer.point,Ext.one,[],v.init,p⟩

def finished (s : State) : Bool :=
  s.c.tape.isEmpty && s.c.calls.isEmpty && s.c.reads.isEmpty && s.c.actions.isEmpty &&
    s.c.prior == 173 && s.history.reverse.map Work.bits == widths

/-- The last two evaluations describe virtual setup columns, outside
the 32-column WHIR batch. The address skips two alignment bits. -/
def virtual (point : List Elem) (xs : Words) : Bool :=
  let linear := fun (p : List Elem) (k : Nat) =>
    dot p ((List.range p.length).map (fun i => Whir.ofNat (2^(k+i))))
  point.length == 24 && equal (get xs 32) (linear (point.take 14) 2) &&
    equal (get xs 33) (linear (point.drop 14) 0)

def ram (tops e xs : Words) (i : Nat) (teardown : Bool) :=
  let hi := add (get xs 33) (Whir.ofNat ((atWord tops i).toNat * 1024))
  let a := add (get e 6) Ext.one
  let common := add a (dot (Ext.group 2 e) [get xs 32,hi])
  let more := [2,3,0,1].map fun j => get xs (4*i+j)
  if teardown then add common (dot (Ext.group 4 (e.drop 12)) more) else common

def gates (inputs : Nat) (tops e xs : Words) : List Elem :=
  let pair := fun (ij : Nat × Nat) => mul (get xs ij.1) (get xs ij.2)
  if inputs = 2 then [(0,1),(2,3)].map pair
  else if inputs = 4 then [(1,3),(5,7),(0,2),(4,6)].map pair
  else (List.range 4).flatMap fun j =>
    [false,true].map fun t => mul (ram tops e xs (2*j) t) (ram tops e xs (2*j+1) t)

def standard (tops e : Words) (a : DenseGkr.State) (k : DenseGkr.Kind) : Bool :=
  match k with
  | .product _ => true
  | .standard n _ => Id.run do
    let s := a.layer
    let some m := DenseGkr.consume Blake.hashes s.point s.seed s.request a.rest | return false
    let xs := m.rest.tape.take k.count
    let f := Ext.horner (gates n tops e xs) s.base
    return equal (mul f m.req.weight) m.req.claim && (n != 8 || virtual m.point xs)

def checkedLayer (tops e : Words) (a : DenseGkr.State) (k : DenseGkr.Kind) : Option DenseGkr.State :=
  if standard tops e a k then DenseGkr.runLayer Blake.hashes a k else none

def front (v : View) (e ref tape calls reads actions : Words) : Option DenseGkr.State := do
  let a ← DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩
  DenseGkr.plan.foldlM (checkedLayer v.tops e) a

def recordOK (pair : Work × (StartRow × Event × Event)) (i : Nat) : Bool :=
  let (w,r,a,b) := pair
  match b with
  | .search seed bits ns ps n =>
    let lanes := if w.bits ≤ 16 then 1 else 2
    decide (r = ⟨w.pre,w.bits,2,some (2*i),some (2*i+1)⟩ ∧
      n = SuffixWire.nonce w.lo w.hi ∧ a = Event.verification w.pre n w.bits ∧
      seed = w.pre ∧ bits = w.bits ∧ ns.length = lanes ∧ ps.length = lanes ∧
      some n.toNat ∈ ps)
  | _ => false

def linked : Nat → List Work → List StartRow → List Event → Bool
  | _,[],[],[] => true
  | i,w::ws,r::rs,a::b::es => recordOK (w,r,a,b) i && linked (i+1) ws rs es
  | _,_,_,_ => false

def matchEvents (s : State) (st ev : List NC4.Sparse.Byte) : Bool :=
  match EventWire.checkPair st ev with
  | some (rows,events) => linked 0 s.history.reverse rows events
  | none => false

def replay (v : View) (e ref tape calls reads actions : Words) : Option Fold := do
  let g ← front v e ref tape calls reads actions
  let lo ← tape[136]?
  let hi ← tape[137]?
  let f ← begin? v e lo hi g
  schedule.foldlM round f

theorem layer_checked {tops e : Words} {a b : DenseGkr.State} {k : DenseGkr.Kind}
    (ok : checkedLayer tops e a k = some b) :
    standard tops e a k = true ∧ DenseGkr.runLayer Blake.hashes a k = some b := by
  unfold checkedLayer at ok
  split at ok
  · exact ⟨by assumption,ok⟩
  · contradiction

theorem strip {tops e : Words} {a b : DenseGkr.State} {ks : List DenseGkr.Kind}
    (ok : ks.foldlM (checkedLayer tops e) a = some b) :
    ks.foldlM (DenseGkr.runLayer Blake.hashes) a = some b := by
  induction ks generalizing a with
  | nil => exact ok
  | cons k ks ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at *
    obtain ⟨mid,layer,tail⟩ := ok
    exact ⟨mid,(layer_checked layer).2,ih tail⟩

theorem from_prefix {v : View} {e ref tape calls reads actions : Words} {u : DenseGkr.State}
    (ok : front v e ref tape calls reads actions = some u) :
    DenseGkr.replay v e ref tape calls reads actions = some u := by
  simp only [front,DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨a,x,y⟩ := ok
  exact ⟨a,x,strip y⟩

theorem work_step {s t : State} {bits n : Nat} {raw : Words}
    (ok : gate s bits n = some (raw,t)) :
    ∃ lo hi tail, s.c.tape = lo :: hi :: tail ∧ t.c.tape = tail ∧
    t.c.pos = s.c.pos + 2 ∧ t.c.prior = s.c.prior + 1 + n ∧
    t.history = ⟨List.ofFn s.seed,lo,hi,bits⟩ :: s.history ∧
    HashRead.passes (Statement.workSeed s.seed lo hi 0) bits = true ∧
    (raw,t.seed) = Gkr.draw Blake.hashes (Statement.workSeed s.seed lo hi) n := by
  simp only [gate] at ok
  split at ok
  · rename_i lo hi tail tape
    simp only [guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,work,_,_,last⟩ := ok
    split at work
    · rename_i pass
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last)
      refine ⟨lo,hi,tail,tape,?_,rfl,rfl,rfl,pass,?_⟩
      · simp [Cursor.skip,tape]
      · rfl
    · contradiction
  · contradiction

theorem quadratic_step {s t : State} {bits : Nat} {q q' a : Elem}
    (ok : quadratic bits s q = some (t,q',a)) :
    ∃ xs u raw z, commit s 18 true = some (xs,u) ∧
    s.c.calls.take 14 = record s.c.pos q ∧ equal q (endpoints xs) = true ∧
    gate u bits 1 = some (raw,z) ∧ a = field raw ∧ q' = Ext.horner (Ext.group 3 xs) a ∧
    t.history = z.history ∧ t.c.calls = s.c.calls.drop 14 := by
  simp only [quadratic,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,header,⟨xs,u⟩,read,_,sum,⟨raw,z⟩,work,last⟩ := ok
  split at header
  · rename_i req
    simp only [Bool.and_eq_true,beq_iff_eq] at req
    split at sum
    · rename_i valid
      simp only [Option.some.injEq,Prod.mk.injEq] at last
      obtain ⟨rfl,rfl,rfl⟩ := last
      exact ⟨xs,u,raw,z,read,req.2,valid,work,rfl,rfl,rfl,rfl⟩
    · contradiction
  · contradiction

theorem order_preserved (r : Round) (raw : Words) :
    (ordered r raw).map Query.input |>.Perm (List.range r.queries) := by
  unfold ordered
  simpa [Function.comp_def] using
    (List.mergeSort_perm ((List.range r.queries).map (fun j =>
      Query.mk (tree r (query r raw j)) (query r raw j) j))
      (fun a b => decide (a.tree < b.tree ∨ (a.tree = b.tree ∧ a.input ≤ b.input)))).map Query.input

theorem linked_at {i : Nat} {ws : List Work} {rs : List StartRow} {es : List Event}
    (ok : linked i ws rs es = true) :
    rs.length = ws.length ∧ es.length = 2*ws.length ∧
    ∀ (k : Nat) (w : Work), ws[k]? = some w →
      ∃ r a b, rs[k]? = some r ∧ es[2*k]? = some a ∧ es[2*k+1]? = some b ∧
        recordOK (w,r,a,b) (i+k) = true := by
  induction ws generalizing i rs es with
  | nil =>
    cases rs <;> cases es <;> simp [linked] at *
  | cons w ws ih =>
    cases rs with
    | nil => simp [linked] at ok
    | cons r rs =>
      match es with
      | [] | [_] => simp [linked] at ok
      | a::b::es =>
        simp only [linked,Bool.and_eq_true] at ok
        obtain ⟨len,twice,occ⟩ := ih ok.2
        refine ⟨by simp [len],by simp [twice,Nat.mul_add,Nat.add_assoc],?_⟩
        intro k x h
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at h
          subst x
          exact ⟨r,a,b,rfl,rfl,rfl,ok.1⟩
        | succ k =>
          have eq : i+k.succ = i+1+k := by omega
          rw [eq,show 2*k.succ = 2*k+1+1 by omega]
          simp only [List.getElem?_cons_succ] at h ⊢
          exact occ k x h

def accepted (v : View) (e ref tape calls reads actions : Words)
    (st ev : List NC4.Sparse.Byte) : Bool :=
  match replay v e ref tape calls reads actions with
  | none => false
  | some f => finished f.s && matchEvents f.s st ev

theorem coverage {v : View} {e ref tape calls reads actions : Words}
    {st ev : List NC4.Sparse.Byte}
    (ok : accepted v e ref tape calls reads actions st ev = true) :
    ∃ g f rs es, front v e ref tape calls reads actions = some g ∧
    g.rest.pos = 9294 ∧ g.rest.tape = tape.drop 9294 ∧ g.rest.calls = calls.drop 4788 ∧
    replay v e ref tape calls reads actions = some f ∧
    f.s.c.tape = [] ∧ f.s.c.calls = [] ∧ f.s.c.reads = [] ∧ f.s.c.actions = [] ∧
    f.s.c.prior = 173 ∧ f.s.history.reverse.map Work.bits = 0 :: CPU.Widths.ff09 .inits_and_teardowns ∧
    EventWire.checkPair st ev = some (rs,es) ∧ rs.length = 36 ∧ es.length = 72 ∧
    ∀ k w, f.s.history.reverse[k]? = some w →
      ∃ r a b, rs[k]? = some r ∧ es[2*k]? = some a ∧ es[2*k+1]? = some b ∧
        recordOK (w,r,a,b) k = true := by
  unfold accepted at ok
  split at ok
  · contradiction
  · rename_i f done
    have trace := done
    simp only [replay,Bind.bind,Option.bind_eq_some_iff] at trace
    obtain ⟨g,pre,_⟩ := trace
    obtain ⟨_,pos,tail,calls'⟩ := DenseGkr.checked_prefix (from_prefix pre)
    simp only [Bool.and_eq_true,finished,beq_iff_eq,List.isEmpty_iff] at ok
    obtain ⟨⟨⟨⟨⟨⟨pt,pc⟩,pr⟩,pa⟩,count⟩,xs⟩,linked'⟩ := ok
    unfold matchEvents at linked'
    split at linked'
    · rename_i rs es events
      obtain ⟨len,n,atPos⟩ := linked_at linked'
      have total : f.s.history.reverse.length = 36 := by
        rw [← List.length_map (f := Work.bits),xs,sizes.2.1]
      rw [total] at len n
      simp only [Nat.zero_add] at atPos
      exact ⟨g,f,rs,es,pre,pos,tail,calls',done,pt,pc,pr,pa,count,xs.trans sizes.1,events,len,n,atPos⟩
    · contradiction

/-- The split reader logs and proof are inputs. The external challenge
is independently checked against the owner and its earlier memory run. -/
def registered (owner e ref tape calls reads actions : Words)
    (startMem eventMem st ev : List NC4.Sparse.Byte) : Bool :=
  match App.decode owner, readRun startMem eventMem with
  | some v,some run =>
    Masks.TopOK v.tops && checkedDraw (seed v) run startMem eventMem e &&
      accepted v e ref tape calls reads actions st ev
  | _,_ => false

theorem from_owner {owner e ref tape calls reads actions : Words}
    {startMem eventMem st ev : List NC4.Sparse.Byte}
    (ok : registered owner e ref tape calls reads actions startMem eventMem st ev = true) :
    ∃ v run, owner = image v ∧ Masks.TopOK v.tops = true ∧
      readRun startMem eventMem = some run ∧
      checkedDraw (seed v) run startMem eventMem e = true ∧
      (∀ (j : Fin 7) (i : Fin 6), e[j.val*6+i.val]? =
        some (reduceRaw (Statement.asWord (NativeSampler.DrawLayout.sample
          (Statement.result (seed v) run.lo run.hi) j.val i)))) ∧
      accepted v e ref tape calls reads actions st ev = true := by
  unfold registered at ok
  split at ok
  · rename_i v r view run
    simp only [Bool.and_eq_true] at ok
    exact ⟨v,r,(canonical_owner view).2.2.2.1,ok.1.1,run,ok.1.2,
      (tower_words ok.1.2).2.2,ok.2⟩
  · contradiction

theorem commit_words {s t : State} {n : Nat} {reduced : Bool} {xs : Words}
    (ok : commit s n reduced = some (xs,t)) :
    xs = s.c.tape.take n ∧ xs.length = n ∧
    (reduced = true → xs.all canonical = true) ∧
    t.seed = Blake.hashes.chain s.seed xs ∧ t.c.tape = s.c.tape.drop n ∧
    t.c.pos = s.c.pos+n ∧ t.c.prior = s.c.prior ∧ t.c.reads = s.c.reads ∧
    t.c.actions = s.c.actions.drop (11+n) ∧ t.history = s.history := by
  simp only [commit,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,check,mid,absorbed,out⟩ := ok
  obtain ⟨p,q,_,count,acts,raw⟩ := DenseGkr.absorb_width absorbed
  split at check
  · rename_i len
    simp only [Bool.and_eq_true,beq_iff_eq] at len
    simp only [Option.some.injEq,Prod.mk.injEq] at out
    obtain ⟨rfl,rfl⟩ := out
    refine ⟨rfl,len.1,?_,rfl,?_,?_,?_,?_,?_,rfl⟩
    · intro h
      simpa only [h,Bool.not_true,Bool.false_or] using len.2
    all_goals simp only [Cursor.skip,q,p,count,raw,acts,len.1,Nat.add_zero,List.length_nil,List.drop_zero]
  · contradiction

theorem fold_equation {r : Round} {f g : Fold} {alphas : List Elem}
    (ok : finish r f alphas = some g) :
    ∃ data s raw t z w, commit f.s 12 true = some (data,s) ∧
      gate s r.queryBits r.blocks = some (raw,t) ∧
      opens ⟨r,f.cap,f.gamma,alphas,tensor alphas,#[],some (Ext.group 2 data)⟩
        (ordered r raw) ⟨{c := t.c},zero,[]⟩ = some w ∧ f.z = [z] ∧
      f.entries.length = 576 ∧ equal (expected z f.scale f.entries (Ext.group 2 data)) f.claim = true ∧
      g.s.c = w.stack.c := by
  simp only [finish,guard,pure,Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨data,s⟩,c,⟨raw,t⟩,gateOK,w,opened,rest⟩ := ok
  split at rest
  · rename_i z last
    simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨_,endCheck,result⟩ := rest
    split at endCheck
    · rename_i yes
      simp only [Bool.and_eq_true,beq_iff_eq] at yes
      cases result
      exact ⟨data,s,raw,t,z,w,c,gateOK,opened,last,yes.1,yes.2,rfl⟩
    · contradiction
  · contradiction

#print axioms sizes
#print axioms layer_checked
#print axioms strip
#print axioms from_prefix
#print axioms work_step
#print axioms quadratic_step
#print axioms order_preserved
#print axioms linked_at
#print axioms coverage
#print axioms from_owner
#print axioms commit_words
#print axioms fold_equation

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWhir
