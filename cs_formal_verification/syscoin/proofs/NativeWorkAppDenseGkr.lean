import NativeWorkAppWeighted
import NativeWorkGkrDigestSteps

/-!
Replay the uncompressed standalone verifier's weighted requests. This is
the two-output circuit, with no lookup evaluations following its two
memory slices. The three standard layers have different terminal checks
from the twenty product layers. Keep that distinction explicit.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkr
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
attribute [local irreducible] Blake.hashes Statement.hash
attribute [local instance] pPrime quadFact cubicFact

def incoming (v : View) (e : Words) : Seed := Blake.hashes.hash (v.tops ++ e ++ v.init)

def start (v : View) (e : Words) (lo hi : Word) (frame : Words) : Layer :=
  let pow := Statement.workSeed (incoming v e) lo hi
  let lookup := (draw Blake.hashes pow 2).2
  let ch := draw Blake.hashes (Blake.hashes.chain lookup frame) 4
  let raw := (ch.1.take 30).map reduceRaw
  let p := Ext.group 4 raw
  ⟨ch.2,p,[Reduction.claim frame false p,Reduction.claim frame true p],Ext.get raw 4⟩

theorem first (v : View) (e : Words) (lo hi : Word) (frame : Words) :
    let s := start v e lo hi frame
    s.point.length = 4 ∧ s.request = Weighted.request frame s.point s.base := by
  dsimp only
  refine ⟨?_,rfl⟩
  simp only [start,Ext.group,List.length_map,List.length_range]

def record (pos : Nat) (q : Request) : Words :=
  [BitVec.ofNat 32 pos,1] ++ Ext.toList q.claim ++ Ext.toList q.weight

structure Cursor where
  pos : Nat
  tape : Words
  calls : Words
  prior : Nat
  reads : Words
  actions : Words

def Cursor.skip (c : Cursor) (n : Nat) : Cursor :=
  {c with pos := c.pos+n, tape := c.tape.drop n}

def Cursor.next (c : Cursor) : Cursor := {c.skip 24 with calls := c.calls.drop 14, actions := c.actions.drop 46}

def fields (xs : Words) (n : Nat) := xs.length == n && xs.all canonical

def direct (h : Hashes) (s : Seed) (c : Cursor) :=
  let xs := c.tape.take 24
  GkrDigestSteps.commit c.prior (s.get,xs) ++ GkrDigestSteps.digest c.prior (h.chain s xs).get

def validRound (h : Hashes) (s : Seed) (c : Cursor) (q : Request) :=
  c.pos < 2^32 && c.calls.take 14 == record c.pos q &&
    fields (c.tape.take 24) 24 && roundOK q (c.tape.take 24) &&
    c.actions.take 46 == direct h s c

structure End where
  seed : Seed
  req : Request
  point : List Elem
  rest : Cursor

def consume (h : Hashes) : List Elem → Seed → Request → Cursor → Option End
  | [],s,q,c => some ⟨s,q,[],c⟩
  | p::ps,s,q,c =>
    if validRound h s c q then
      let u := Gkr.step h s p (c.tape.take 24)
      (consume h ps u.1 u.2.2 c.next).map fun m => {m with point := u.2.1 :: m.point}
    else none

theorem checked_round {h : Hashes} {s : Seed} {c : Cursor} {q : Request} (ok : validRound h s c q = true) :
    c.pos < 2^32 ∧ c.calls.take 14 = record c.pos q ∧
    (c.tape.take 24).length = 24 ∧ (c.tape.take 24).all canonical = true ∧
    roundOK q (c.tape.take 24) = true ∧ c.actions.take 46 = direct h s c := by
  simpa only [validRound,fields,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using ok

theorem consume_width {h : Hashes} {ps : List Elem} {s : Seed} {q : Request}
    {c : Cursor} {m : End} (ok : consume h ps s q c = some m) :
    m.point.length = ps.length ∧ m.rest.pos = c.pos + 24*ps.length ∧
    m.rest.tape = c.tape.drop (24*ps.length) ∧ m.rest.calls = c.calls.drop (14*ps.length) := by
  induction ps generalizing s q c m with
  | nil =>
    simp only [consume,Option.some.injEq] at ok
    subst m
    simp
  | cons p ps ih =>
    rw [consume] at ok
    split at ok
    · obtain ⟨z,yes,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨a,b,d,e⟩ := ih yes
      simp only [List.length_cons,a,b,d,e,Cursor.next,Cursor.skip,List.drop_drop,Nat.mul_add,
        Nat.mul_one,Nat.add_assoc, Nat.add_comm 24 (24 * _), Nat.add_comm 14 (14 * _),and_self]
    · contradiction

/-- On the full-word path the verifier never infers a coefficient.
The step and failure event still have the same interpretation as on
the sidecar path, even when the equality factor vanishes. -/
theorem consume_loss (ts : Local.Terms) (z : List L) {h : Hashes} {ps : List Elem}
    {s : Seed} {q : Request} {c : Cursor} {m : End}
    (ok : consume h ps s q c = some m)
    (wrong : ¬ Local.correct ts z ps q)
    (done : Host.Tower.decode m.req.claim =
      NativeSampler.Layer.relation ts (z ++ m.point.map Host.Tower.decode) *
      Host.Tower.decode m.req.weight) :
    ∃ a ∈ Local.scan h ts ps s q z c.tape, Local.loss a.1 a.2 := by
  induction ps generalizing z s q c m with
  | nil =>
    simp only [consume,Option.some.injEq] at ok
    subst m
    exact (wrong done).elim
  | cons p ps ih =>
    rw [consume] at ok
    split at ok
    · rename_i guard
      obtain ⟨last,more,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨_,_,len,_,ends,_⟩ := checked_round guard
      let b : Local.Frame := ⟨ts,z,q,s,p,ps,c.tape.take 24⟩
      let u := Gkr.step h s p (c.tape.take 24)
      rw [Local.scan]
      by_cases agrees : Local.correct ts (z ++ [Host.Tower.decode u.2.1]) ps u.2.2
      · exact ⟨(b,b.draw h),List.mem_cons_self,
          (Local.step_loss b h).mpr ⟨⟨len,ends,wrong⟩,.inl agrees⟩⟩
      · have finalEq : Host.Tower.decode last.req.claim =
            NativeSampler.Layer.relation ts ((z ++ [Host.Tower.decode u.2.1]) ++
              last.point.map Host.Tower.decode) * Host.Tower.decode last.req.weight := by
          rw [List.append_assoc]
          exact done
        obtain ⟨a,mem,bad⟩ := ih _ more agrees finalEq
        exact ⟨a,List.mem_cons_of_mem _ mem,bad⟩
    · contradiction

def pairEnd (base : Elem) (q : Request) (xs : Words) :=
  let prod := fun i => Ext.mul (Ext.get xs i) (Ext.get xs (i+1))
  Ext.equal (Ext.mul (Ext.horner [prod 0,prod 2] base) q.weight) q.claim

def splitPair (h : Hashes) (m : End) (xs : Words) : Layer :=
  let ch := draw h (h.chain m.seed xs) 2
  let raw := (ch.1.take 12).map reduceRaw
  let last := Ext.get raw 0
  let claims := [0,1].map fun j => Ext.dot (Ext.group 2 (xs.drop (12*j))) (Ext.eqs [last])
  ⟨ch.2,last :: m.point,claims,Ext.get raw 1⟩

structure State where
  layer : Layer
  rest : Cursor

inductive Kind where
  | product (dim : Nat)
  | standard (inputs outputs : Nat)
  deriving DecidableEq

def Kind.size : Kind → Nat
  | .product n => n
  | .standard .. => 24

def Kind.count : Kind → Nat
  | .product _ => 24
  | .standard _ n => 6*n

def Kind.inputs : Kind → Nat
  | .product _ => 2
  | .standard n _ => n

def Cursor.absorb (c : Cursor) (s : Seed) (xs : Words) (reads : Words)
    (n : Nat) : Option Cursor :=
  let a := GkrDigestSteps.commit c.prior (s.get,xs)
  if c.actions.take a.length == a && c.reads.take reads.length == reads then
    some { c with actions := c.actions.drop a.length, reads := c.reads.drop reads.length, prior := c.prior+n }
  else none

def transition (h : Hashes) (k : Kind) (a : Layer) (m : End) (xs : Words) : Option Layer :=
  match k with
  | .product _ => do
    guard (pairEnd a.base m.req xs)
    pure (splitPair h m xs)
  | .standard _ n =>
    let seed := h.chain m.seed xs
    let base := Ext.get ((List.ofFn seed).map reduceRaw) 0
    pure (Layer.mk seed m.point (Ext.group n xs) base)

def runLayer (h : Hashes) (st : State) (k : Kind) : Option State := do
  let a := st.layer
  guard (a.point.length == k.size && a.claims.length == k.inputs)
  let m ← consume h a.point a.seed a.request st.rest
  let xs := m.rest.tape.take k.count
  guard (fields xs k.count)
  let b ← transition h k a m xs
  let n := match k with | .product _ => 2 | .standard .. => 1
  let raw := VerifierReads.raw n (draw h (h.chain m.seed xs) n).1
  let rest ← m.rest.absorb m.seed xs raw n
  return ⟨b,rest.skip k.count⟩

def plan := (List.range 20).map (fun j => Kind.product (4+j)) ++
  [.standard 2 4,.standard 4 8,.standard 8 34]

def span (ks : List Kind) := ((ks.map Kind.size).sum, (ks.map Kind.count).sum)

theorem schedule : span plan = (342,756) ∧ 330+342*24+756 = 9294 := by decide +kernel

variable {h : Hashes} {a b : State}

theorem absorb_width {c r : Cursor} {s : Seed} {xs reads : Words} {n : Nat}
    (ok : c.absorb s xs reads n = some r) :
    r.pos = c.pos ∧ r.tape = c.tape ∧ r.calls = c.calls ∧ r.prior = c.prior + n ∧
    r.actions = c.actions.drop (11+xs.length) ∧ r.reads = c.reads.drop reads.length := by
  simp only [Cursor.absorb] at ok
  split at ok
  · cases ok
    simp [GkrDigestSteps.commit]
    omega
  · contradiction

/-- Sizes are derived from successful reads, including the two groups of
read/write products and each standard-layer evaluation buffer. -/
theorem layer_width {k : Kind} (ok : runLayer h a k = some b) :
    b.rest.pos = a.rest.pos + 24*k.size + k.count ∧
    b.rest.tape = a.rest.tape.drop (24*k.size + k.count) ∧
    b.rest.calls = a.rest.calls.drop (14*k.size) := by
  simp only [runLayer,bind,Option.bind_eq_some_iff,guard,pure] at ok
  obtain ⟨_,shape,m,walk,_,_,_,_,r,absorbed,eq⟩ := ok
  split at shape
  · rename_i valid
    simp only [Bool.and_eq_true,beq_iff_eq] at valid
    obtain ⟨_,pos,tape,calls⟩ := consume_width walk
    rw [valid.1] at pos tape calls
    obtain ⟨p,t,w,_⟩ := absorb_width absorbed
    cases eq
    simp only [Cursor.skip,p,t,w,pos,tape,calls,List.drop_drop,and_self]
  · contradiction

theorem plan_width {ks : List Kind} (ok : ks.foldlM (runLayer h) a = some b) :
    b.rest.pos = a.rest.pos + 24*(span ks).1 + (span ks).2 ∧
    b.rest.tape = a.rest.tape.drop (24*(span ks).1 + (span ks).2) ∧
    b.rest.calls = a.rest.calls.drop (14*(span ks).1) := by
  induction ks generalizing a with
  | nil =>
    have eq : some a = some b := ok
    cases eq
    simp [span]
  | cons k ks ih =>
    simp only [List.foldlM_cons,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨u,left,right⟩ := ok
    obtain ⟨p,t,c⟩ := layer_width left
    obtain ⟨p',t',c'⟩ := ih right
    rw [p',t',c',p,t,c,List.drop_drop,List.drop_drop]
    simp only [span,List.map_cons,List.sum_cons,Nat.mul_add]
    constructor
    · omega
    · constructor
      · congr 1
        omega
      · trivial

theorem boundary (ok : plan.foldlM (runLayer h) a = some b) (pos : a.rest.pos = 330) :
    b.rest.pos = 9294 ∧ b.rest.tape = a.rest.tape.drop 8964 ∧
    b.rest.calls = a.rest.calls.drop 4788 := by
  have bound := plan_width ok
  rw [schedule.1,pos] at bound
  exact bound

#print axioms absorb_width
#print axioms layer_width
#print axioms plan_width
#print axioms boundary

def begin? (v : View) (e ref : Words) (c : Cursor) : Option State := do
  guard (e.length == 42 && v.tops.length == 8 && v.init.length == 128 && c.pos == 0)
  guard (c.tape.take 136 == v.tops ++ v.init)
  let lo ← c.tape[136]?
  let hi ← c.tape[137]?
  let xs := (c.tape.drop 138).take 192
  guard (Reduction.frame xs 6 && xs == ref)
  let d := incoming v e
  let pow := Statement.workSeed d lo hi
  let lookup := draw Blake.hashes pow 2
  let rd := [0] ++ List.ofFn d ++ [lo,hi,0] ++ List.ofFn pow ++ VerifierReads.raw 2 lookup.1
  guard (c.prior == 0 && c.reads.take rd.length == rd)
  let init := {c with prior := 3,reads := c.reads.drop rd.length}
  let ch := draw Blake.hashes (Blake.hashes.chain lookup.2 xs) 4
  let rest ← init.absorb lookup.2 xs (VerifierReads.raw 4 ch.1) 4
  return ⟨start v e lo hi xs,rest.skip 330⟩

def replay (v : View) (e ref tape calls reads actions : Words) : Option State := do
  let s ← begin? v e ref ⟨0,tape,calls,0,reads,actions⟩
  plan.foldlM (runLayer Blake.hashes) s

theorem checked_front {v : View} {e ref tape calls reads actions : Words} {u : State}
    (ok : begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some u) :
    ∃ lo hi, tape.take 136 = v.tops ++ v.init ∧ tape[136]? = some lo ∧ tape[137]? = some hi ∧
    (tape.drop 138).take 192 = ref ∧ Reduction.frame ref 6 = true ∧
    u.layer = start v e lo hi ref ∧ u.rest.pos = 330 ∧ u.rest.tape = tape.drop 330 ∧
    u.rest.calls = calls ∧ u.rest.prior = 7 := by
  simp only [begin?,bind,Option.bind_eq_some_iff,guard,pure] at ok
  obtain ⟨_,_,_,head,lo,left,hi,right,_,frame,_,_,r,absorbed,eq⟩ := ok
  split at head
  · rename_i cap
    split at frame
    · rename_i rows
      simp only [Bool.and_eq_true,beq_iff_eq] at rows
      obtain ⟨pos,tail,req,prior,_⟩ := absorb_width absorbed
      cases eq
      rw [← rows.2]
      exact ⟨lo,hi,beq_iff_eq.mp cap,left,right,rfl,rows.1,rfl,by
        rw [Cursor.skip,pos],by rw [Cursor.skip,tail],req,prior⟩
    · contradiction
  · contradiction

theorem checked_prefix {v : View} {e ref tape calls reads actions : Words} {u : State}
    (ok : replay v e ref tape calls reads actions = some u) :
    (tape.drop 138).take 192 = ref ∧ u.rest.pos = 9294 ∧ u.rest.tape = tape.drop 9294 ∧
    u.rest.calls = calls.drop 4788 := by
  simp only [replay,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨initial,front,path⟩ := ok
  obtain ⟨_,_,_,_,_,frame,_,_,pos,tail,calls,_⟩ := checked_front front
  obtain ⟨stop,rest,requests⟩ := boundary path pos
  rw [tail,List.drop_drop] at rest
  rw [calls] at requests
  exact ⟨frame,stop,rest,requests⟩

#print axioms checked_front
#print axioms checked_prefix

/-- Only require the two actual slices of this component. No dummy
frames for the other ten jobs enter the checked request. -/
theorem reference_request {d : Masks.Jobs} {v : View} {e frame ws : Words}
    {cols : Reduction.Column} (lo hi : Word)
    (cap : Masks.capture ws v.tops d = true) (issued : Compiled.Emits d v.tops e cols)
    (ok : ∀ wr, Reduction.check frame 6 wr (Reduction.reference 6 (cols 6 wr)) = true) :
    let s := start v e lo hi frame
    Local.correct (Weighted.batch d v.tops e 6 s.base) [] s.point s.request := by
  dsimp only
  obtain ⟨len,eq⟩ := first v e lo hi frame
  rw [eq]
  exact Weighted.pair_of_match (Weighted.matches_reference
    (Compiled.rows_match cap issued) ok) _ len _

noncomputable section
open NativeSampler.Layer
open Host.Tower (decode model_mul)
open Reduction (model_add model_one model_zero)

/-- Ordered children stay separate until after the fresh split. -/
abbrev Four := (L × L) × (L × L)

def received (xs : Words) : Four :=
  let x := fun i => Host.Tower.decode (Ext.get xs i)
  ((x 0,x 1),(x 2,x 3))

def interpolate (f : Nat → L) (k : Nat) (p : List L) : L × L :=
  (interp (Weighted.child f k false) p,interp (Weighted.child f k true) p)

def expected (f g : Nat → L) (k : Nat) (p : List L) : Four :=
  (interpolate f k p,interpolate g k p)

def terms (f g : Nat → L) (k : Nat) (b : L) : Local.Terms :=
  [(1,Weighted.child f k false,Weighted.child f k true),
   (b,Weighted.child g k false,Weighted.child g k true)]

def combine (b : L) (u : L × L) := u.1 + u.2*b
def line (r : L) (x : L × L) := (1-r)*x.1 + r*x.2
def splitAt (r : L) (u : Four) := (line r u.1,line r u.2)

theorem terminal {base : Elem} {xs : Words} {q : Request} (f g : Nat → L)
    (k : Nat) (p : List L) (ok : pairEnd base q xs = true)
    (same : received xs = expected f g k p) :
    Host.Tower.decode q.claim = relation (terms f g k (Host.Tower.decode base)) p *
      Host.Tower.decode q.weight := by
  let val : Four → L := fun t =>
    (t.1.1*t.1.2 + t.2.1*t.2.2*Host.Tower.decode base) * Host.Tower.decode q.weight
  refine Eq.trans (b := val (received xs)) ?_ ?_
  · unfold pairEnd Ext.equal at ok
    have eq := congrArg (fun w => Native.point (w.map BitVec.toNat)) (beq_iff_eq.mp ok).symm
    change Host.Tower.decode q.claim =
      Host.Tower.decode (Ext.mul (Ext.horner _ base) q.weight) at eq
    rw [eq]
    simp only [val,received,Ext.horner,List.foldr_cons,List.foldr_nil,
      model_mul,model_add,model_zero,zero_mul,add_zero]
  · rw [same]
    simp only [val,expected,interpolate,terms,relation,one_mul,add_zero]
    ring

theorem child_loss {h : Hashes} {s : Layer} {m : End} {c : Cursor} {xs : Words}
    (f g : Nat → L) (k : Nat)
    (ok : consume h s.point s.seed s.request c = some m)
    (gate : pairEnd s.base m.req xs = true)
    (wrong : ¬ Local.correct (terms f g k (Host.Tower.decode s.base)) [] s.point s.request) :
    (∃ a ∈ Local.scan h (terms f g k (Host.Tower.decode s.base))
      s.point s.seed s.request [] c.tape, Local.loss a.1 a.2) ∨
    received xs ≠ expected f g k (m.point.map Host.Tower.decode) := by
  by_cases eq : received xs = expected f g k (m.point.map Host.Tower.decode)
  · exact .inl (consume_loss _ _ ok wrong (terminal _ _ _ _ gate eq))
  · exact .inr eq

theorem line_value (xs : Words) (x : Elem) :
    Host.Tower.decode (Ext.dot (Ext.group 2 xs) (Ext.eqs [x])) =
    line (Host.Tower.decode x) (Host.Tower.decode (Ext.get xs 0), Host.Tower.decode (Ext.get xs 1)) := by
  rw [Reduction.inner,Reduction.eq_order,show Ext.group 2 xs = [Ext.get xs 0,Ext.get xs 1] from rfl]
  simp [line,Reduction.weights,Reduction.dot]
  ring

def splitCoord (h : Hashes) (m : End) (xs : Words) : Elem :=
  Ext.get (((draw h (h.chain m.seed xs) 2).1.take 12).map reduceRaw) 0

theorem split_value (h : Hashes) (m : End) (xs : Words) :
    let a := splitPair h m xs
    let r := Host.Tower.decode (splitCoord h m xs)
    Host.Tower.decode a.request.claim = combine (Host.Tower.decode a.base) (splitAt r (received xs)) := by
  dsimp only
  have bank (j : Nat) : Ext.get (xs.drop 12) j = Ext.get xs (2+j) := by
    unfold Ext.get
    apply congrArg Ext.packed
    funext i
    simp only [RetainedEpilogue.atWord,List.getElem?_drop]
    congr 2
    omega
  simp only [Layer.request,Layer.total,splitPair,splitCoord,List.map_cons,List.map_nil,
    Nat.mul_zero,Nat.mul_one,List.drop_zero,Ext.horner,List.foldr_cons,List.foldr_nil,
    model_add,model_mul,model_zero,zero_mul,add_zero,line_value,bank,combine,splitAt,received]

/-- These alternatives concern the actual two fresh values. This makes no
claim that either value is uniform conditional on a preceding failure. -/
theorem keep_children (h : Hashes) (m : End) (xs : Words) (truth : Four)
    (bad : received xs ≠ truth) :
    let r := Host.Tower.decode (splitCoord h m xs)
    let a := splitPair h m xs
    let b := Host.Tower.decode a.base
    (received xs ≠ truth ∧ splitAt r (received xs) = splitAt r truth) ∨
    (splitAt r (received xs) ≠ splitAt r truth ∧
      combine b (splitAt r (received xs)) = combine b (splitAt r truth)) ∨
    Host.Tower.decode a.request.claim ≠ combine b (splitAt r truth) := by
  dsimp only
  rw [split_value]
  by_cases same : splitAt (Host.Tower.decode (splitCoord h m xs)) (received xs) =
      splitAt (Host.Tower.decode (splitCoord h m xs)) truth
  · exact .inl ⟨bad,same⟩
  · right
    exact or_iff_not_imp_right.mpr fun eq => ⟨same,not_not.mp eq⟩

theorem product_interp (f : Nat → L) (k : Nat) (p : List L) (x : L) :
    NativeSampler.Layer.weighted (x::p) (Local.remainingFn (Weighted.terms f k) []) =
      line x (interpolate f (k+1) p) := by
  rw [← Weighted.weighted_step,Weighted.coefficients,interp]
  rfl

theorem next_reference (f g : Nat → L) (k : Nat) (p : List L) (x b : L) :
    NativeSampler.Layer.weighted (x::p) (Local.remainingFn (terms f g k b) []) =
      combine b (splitAt x (expected f g (k+1) p)) := by
  have split : Local.remainingFn (terms f g k b) [] =
      fun y => Local.remainingFn (Weighted.terms f k) [] y +
        Local.remainingFn (Weighted.terms g k) [] y * b := by
    funext y
    simp only [terms,Local.remainingFn,Weighted.terms,List.nil_append,relation]
    ring
  rw [split,Weighted.combine,product_interp,product_interp]
  rfl

theorem next_correct (h : Hashes) (m : End) (xs : Words) (f g : Nat → L) (k : Nat) :
    let a := splitPair h m xs
    let r := Host.Tower.decode (splitCoord h m xs)
    let truth := expected f g (k+1) (m.point.map Host.Tower.decode)
    Local.correct (terms f g k (Host.Tower.decode a.base)) [] a.point a.request ↔
      Host.Tower.decode a.request.claim = combine (Host.Tower.decode a.base) (splitAt r truth) := by
  dsimp only
  rw [Local.correct, show (splitPair h m xs).point = splitCoord h m xs :: m.point from rfl,
    List.map_cons,next_reference,show (splitPair h m xs).request.weight = Ext.one from rfl,
    model_one,mul_one]

/-- A surviving mismatch is the wrong request for the next product
layer, with one more coordinate and one fewer fold. At depth zero a
separate main-layer argument must take over. -/
theorem one_down {h : Hashes} {s : Layer} {m : End} {c : Cursor} {xs : Words}
    (f g : Nat → L) (k : Nat)
    (ok : consume h s.point s.seed s.request c = some m)
    (gate : pairEnd s.base m.req xs = true)
    (wrong : ¬ Local.correct (terms f g (k+1) (Host.Tower.decode s.base)) [] s.point s.request) :
    let a := splitPair h m xs
    let b := Host.Tower.decode a.base
    let r := Host.Tower.decode (splitCoord h m xs)
    let truth := expected f g (k+1) (m.point.map Host.Tower.decode)
    (∃ z ∈ Local.scan h (terms f g (k+1) (Host.Tower.decode s.base))
      s.point s.seed s.request [] c.tape, Local.loss z.1 z.2) ∨
    (received xs ≠ truth ∧ splitAt r (received xs) = splitAt r truth) ∨
    (splitAt r (received xs) ≠ splitAt r truth ∧
      combine b (splitAt r (received xs)) = combine b (splitAt r truth)) ∨
    ¬ Local.correct (terms f g k b) [] a.point a.request := by
  dsimp only
  rcases child_loss f g (k+1) ok gate wrong with loss | mismatch
  · exact .inl loss
  · right
    have link := next_correct h m xs f g k
    dsimp only at link
    rw [link]
    exact keep_children h m xs _ mismatch

theorem separation (a b : Four) (diff : a ≠ b) :
    (∃ r, splitAt r a ≠ splitAt r b) ∧
    ∀ r, splitAt r a ≠ splitAt r b → ∃ y, combine y (splitAt r a) ≠ combine y (splitAt r b) := by
  constructor
  · by_contra! eq
    have z := eq 0
    have o := eq 1
    simp [splitAt,line] at z o
    exact diff (Prod.ext (Prod.ext z.1 o.1) (Prod.ext z.2 o.2))
  · intro r ne
    generalize splitAt r a = x at *
    generalize splitAt r b = y at *
    by_contra! eq
    have z := eq 0
    have o := eq 1
    simp only [combine,mul_zero,add_zero] at z
    simp only [combine,mul_one,z,add_right_inj] at o
    exact ne (Prod.ext z o)

#print axioms product_interp
#print axioms next_reference
#print axioms next_correct
#print axioms one_down
#print axioms separation
end

#print axioms reference_request
#print axioms terminal
#print axioms child_loss
#print axioms line_value
#print axioms split_value
#print axioms keep_children

#print axioms first
#print axioms consume_width
#print axioms consume_loss
#print axioms schedule
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkr
