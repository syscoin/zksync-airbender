import NativeReceipt

/-!
NC4 release e39610a6. An accepting run of a specified
NC4 *model* exposes one receipt boundary. The two component walks, memory
argument and hash implementation are parameters. We neither translate Rust nor
assume that any proof establishes execution of its child.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
namespace RetainedEpilogue
open NativeChain
open NC4.Sidecar (Word Words Event Plan Walk)
open NC4.Sidecar.Setup (Cache)
variable {A B : Type} {t : Cache}

def readN : Nat → (Words → Plan A) → Plan A
  | 0, k => k []
  | n+1, k => .read (fun _ => true) fun w => readN n fun xs => k (w :: xs)

theorem splitRead {n : Nat} {k : Words → Plan A} {es : List Event} {out : A}
    (ok : Walk t (readN n k) es out) :
    ∃ ws tail, ws.length = n ∧ es = ws.map Event.explicit ++ tail ∧ Walk t (k ws) tail out := by
  induction n generalizing k es with
  | zero => exact ⟨[],es,rfl,rfl,ok⟩
  | succ n ih =>
    rw [readN] at ok
    cases ok with
    | @explicit _ w _ rest _ _ next =>
      obtain ⟨xs,tail,len,eq,h⟩ := ih next
      exact ⟨w::xs,tail,congrArg Nat.succ len,by rw [eq]; rfl,h⟩

def bind : Plan A → (A → Plan B) → Plan B
  | .done x, k => k x
  | .reject, _ => .reject
  | .read v f, k => .read v fun w => bind (f w) k
  | .infer x p, k => .infer x (bind p k)
  | .cache q f, k => .cache q fun d => bind (f d) k

theorem splitBind {p : Plan A} {k : A → Plan B} {es : List Event} {out : B}
    (ok : Walk t (bind p k) es out) :
    ∃ x front tail, es = front ++ tail ∧ Walk t p front x ∧ Walk t (k x) tail out := by
  induction p generalizing es with
  | done x => exact ⟨x,[],es,rfl,.done _,ok⟩
  | reject => rw [bind] at ok; cases ok
  | read v f ih =>
    rw [bind] at ok
    cases ok with
    | @explicit _ w _ _ _ h next =>
      obtain ⟨x,a,b,e,pa,kb⟩ := ih w next
      exact ⟨x, .explicit w::a,b,by rw [e]; rfl,.explicit h pa,kb⟩
  | infer w p ih =>
    rw [bind] at ok
    cases ok with
    | inferred next =>
      obtain ⟨x,a,b,e,pa,kb⟩ := ih next
      exact ⟨x, .inferred w::a,b,by rw [e]; rfl,.inferred pa,kb⟩
  | cache q f ih =>
    rw [bind] at ok
    cases ok with
    | cached next =>
      obtain ⟨x,a,b,e,pa,kb⟩ := ih _ next
      exact ⟨x, .cached q _::a,b,by rw [e]; rfl,.cached pa,kb⟩

def atWord (xs : Words) (i : Nat) : Word := xs[i]?.getD 0
def value (h : Words) (r : Nat) : Word := atWord h (128 + 3*r)
def child (h : Words) : Receipt :=
  ⟨fun i => value h (10+i.val), fun i => value h (18+i.val),
   ⟨(value h 26).toNat,(value h 27).toNat,(value h 28).toNat,(value h 29).toNat⟩⟩

def slot (xs : Words) (s : Nat) : Digest := fun i => atWord xs (8*s + i.val)
def image (xs : Words) : Image :=
  ⟨slot xs 0,slot xs 1,slot xs 2,slot xs 3,slot xs 4,slot xs 5,slot xs 6,slot xs 7⟩

def unified (h : Words) := (atWord h 269).toNat
def trailing (h : Words) := (atWord h 270).toNat
def validHead (h : Words) : Bool :=
  value h 0 == 0 && ((h.drop 227).take 42).all (fun w => decide (w.toNat < 2013265921))
    && decide (1 ≤ trailing h ∧ trailing h ≤ unified h ∧ unified h ≤ 4095)

theorem localCounts {h : Words} (ok : validHead h = true) :
    0 < unified h ∧ trailing h ≤ unified h ∧ 0 < trailing h ∧ unified h ≤ 4095 := by
  simp only [validHead,Bool.and_eq_true,decide_eq_true_eq] at ok
  omega

/-- The terminal end-parameter digest excludes the two timestamp words.
The hash is an interface, not a claim of faithful BLAKE2s evaluation. -/
def program (digest : Words → Digest) (h : Words) :=
  digest ((atWord h 224 :: List.replicate 15 0) ++ h.take 128)

def layer (digest : Words → Digest) (h : Words) (b : Word) : Layer :=
  ⟨program digest h,
   [(.unified_reduced_machine,unified h), (.blake2_with_extended_control,b.toNat),
    (.bigint_with_extended_control,0), (.keccak_special5,0), (.keccak_theta_rho,0),
    (.keccak_column_parity,0), (.keccak_chi5,0)]⟩

def prev (r : Nat) : Stage := match r with
  | 0 => .bridge
  | n+1 => .loop n

theorem prev_state (r : Nat) : (prev r).state = ⟨0,r,0,3⟩ := by cases r <;> rfl
theorem prev_next (r : Nat) : (prev r).next = .loop r := by cases r <;> rfl

theorem layout {h : Words} (ok : validHead h = true) (digest : Words → Digest) (b : Word) (r : Nat) :
    shape (prev r).next (layer digest h b) := by
  rw [prev_next]
  refine ⟨rfl, ?_⟩
  intro k n mem
  simp only [layer, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [delegates, (localCounts ok).1]

/-- The two possible successful UnifiedWithDelegation counter updates.
Other consistency checks can reject before this projection. -/
def advance (s : NC1.Regs) : NC1.Regs :=
  if s.word / 2 % 2 = 1 then {s with unified := s.unified+1}
  else {s with word := s.word ||| 2}

theorem acceptedState {s : NC1.Regs} {r : Nat}
    (self : s.unified ≠ 0 → s.word / 2 % 2 = 1)
    (post : advance s = ⟨0,r,0,3⟩) (pos : 0 < r) :
    s = (prev s.unified).state ∧ r = s.unified + 1 := by
  rw [prev_state]
  cases s with
  | mk u a b m =>
    unfold advance at post
    split at post
    · simp only [NC1.Regs.mk.injEq] at post ⊢
      exact ⟨⟨post.1,trivial,post.2.2.1,post.2.2.2⟩,post.2.1.symm⟩
    · simp only [NC1.Regs.mk.injEq] at post
      have : a = 0 := by
        rename_i neg
        exact Classical.byContradiction (fun h => neg (self h))
      omega

/-- A normalized epilogue after the memory argument. This checks only the
conditions used in the projection. Rust also checks empty slots and complete
counter consistency. Dropping these extra guards overapproximates success. -/
def finish (c : Checks) (digest : Words → Digest) (h : Words) (b : Word) (xs : Words) :
    Option Receipt := do
  let (s,total) ← NC1.inherit (unified h + b.toNat) (child h).wire
  if s.unified ≠ 0 ∧ s.word / 2 % 2 ≠ 1 then none else
  let i := image xs
  if List.ofFn (c.hash i) ≠ List.ofFn (child h).digest ∨ List.ofFn i.app = List.ofFn blank then none else
  let id := program digest h
  if s.unified ≠ 0 ∧ List.ofFn id ≠ List.ofFn i.unified then none else
  let new := if s.unified = 0 then {i with unified := id} else i
  let wire ← NC1.finish (advance s) total
  return ⟨(child h).statement,c.hash new,wire⟩

def coreProfile (out : Receipt) (r n : Nat) : Prop :=
  0 < r ∧ NC1.decode out.wire = some (⟨0,r,0,3⟩,n)

theorem bill {h : Words} {b : Word} (digest : Words → Digest)
    (cap : unified h + b.toNat ≤ 4095) :
    NC1.scan 4095 0 (charges (layer digest h b)) = some (unified h + b.toNat) := by
  rw [NC1.scan_spec _ (by decide : 0 ≤ 4095)]
  simp [charges,layer,cap]

private theorem good {P : Prop} [Decidable P] {x : Option Receipt} {o : Receipt}
    (ok : (if P then none else x) = some o) : ¬ P ∧ x = some o := by
  by_cases p : P <;> simp_all

theorem endLink {h xs : Words} {b : Word} {c : Checks} {digest : Words → Digest}
    {out : Receipt} {r n : Nat}
    (head : validHead h = true)
    (cap : unified h + b.toNat ≤ 4095)
    (ok : finish c digest h b xs = some out)
    (core : coreProfile out r n)
    (localCheck : c.verified (.loop (r-1)) (layer digest h b) (some (child h)) (child h).statement) :
    Link c out (child h) (prev (r-1)) (layer digest h b) (image xs) (unified h + b.toNat) n := by
  unfold finish at ok
  obtain ⟨⟨s,total⟩,inherited,guards⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨self,rest⟩ := good guards
  obtain ⟨auth,rest⟩ := good rest
  obtain ⟨again,rest⟩ := good rest
  obtain ⟨wire,done,ret⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj ret
  have bound := bill digest cap
  obtain ⟨k,recorded⟩ : ∃ k, NC1.decode (child h).wire = some (s,k) := by
    cases d : NC1.decode (child h).wire with
    | none => simp [NC1.inherit,d] at inherited
    | some pair =>
      obtain ⟨s',k⟩ := pair
      obtain ⟨rfl,_,_⟩ := NC1.inherit_spec bound d inherited
      exact ⟨k,rfl⟩
  obtain ⟨_,_,limit⟩ := NC1.inherit_spec bound recorded inherited
  obtain ⟨pos,decoded⟩ := core
  obtain ⟨post,rfl⟩ := Prod.mk.inj (Option.some.inj (((NC1.finish_spec limit).mp done).symm.trans decoded))
  obtain ⟨before,rfl⟩ := acceptedState (fun p => by
    exact Classical.byContradiction (fun q => self ⟨p,q⟩)) post pos
  have stage : (prev s.unified).next.state = advance s := by
    rw [post,prev_next]; rfl
  refine ⟨layout head digest b _, ?_, rfl, ?_, ?_, ?_, bound, ?_, ?_, ?_⟩
  · rw [prev_next]; exact localCheck
  · exact Boundary.ofFn_eq (Classical.byContradiction (fun bad => auth (Or.inl bad)))
  · intro missing
    exact auth (Or.inr (congrArg List.ofFn missing))
  · intro j same
    have nz : s.unified ≠ 0 := by
      intro z
      rw [z] at same
      contradiction
    exact Boundary.ofFn_eq (Classical.byContradiction (fun bad => again ⟨nz,bad⟩))
  · rw [Nat.add_sub_cancel,← before]; exact inherited
  · rw [Nat.add_sub_cancel,stage]; exact done
  · cases val : s.unified <;> simp [prev,record,layer]

/-!
The modeled final Core route. Prefix and terminal reads have no implicit
coefficients or cache callbacks. Machine proof loops may have either. The
middle is left parametric, but its two event subsequences, inputs, accumulator
results and the Blake count word are fixed by the same successful walk.
-/

structure ComponentChecks (A B : Type) where
  machines : Words → Plan A
  blake : Words → A → Word → Plan B
  memory : Words → A → Word → B → Word → Word → Bool

def close : Option Receipt → Plan Receipt
  | some out => .done out
  | none => .reject

theorem close_ok {es : List Event} {result : Option Receipt} {out : Receipt}
    (w : Walk t (close result) es out) : result = some out ∧ es = [] := by
  cases result <;> rw [close] at w <;> cases w
  exact ⟨rfl,rfl⟩

def requireOK {R : Type} (ok : Bool) (p : Plan R) := if ok then p else .reject

theorem splitGuard {R : Type} {p : Plan R} {es : List Event} {a : R} {ok : Bool}
    (h : Walk t (requireOK ok p) es a) : ok = true ∧ Walk t p es a := by
  unfold requireOK at h
  split at h
  · exact ⟨by assumption,h⟩
  · cases h

def terminal (g : ComponentChecks A B) (c : Checks) (digest : Words → Digest) : Plan Receipt :=
  readN 271 fun h =>
  requireOK (validHead h) <|
  bind (g.machines h) fun a =>
  .read (fun b => decide (unified h + b.toNat ≤ 4095)) fun b =>
  bind (g.blake h a b) fun d =>
  readN 5 fun z =>
  requireOK (z == List.replicate 5 0) <|
  .read (fun _ => true) fun lo =>
  .read (fun _ => true) fun hi =>
  requireOK (g.memory h a b d lo hi) <|
  readN 64 fun xs => close (finish c digest h b xs)

structure Slice (A B : Type) where
  h : Words
  a : A
  uWalk : List Event
  b : Word
  d : B
  bWalk : List Event
  lo : Word
  hi : Word
  xs : Words

def Slice.last (s : Slice A B) : Words := List.replicate 5 0 ++ [s.lo,s.hi] ++ s.xs
def Slice.events (s : Slice A B) : List Event :=
  s.h.map Event.explicit ++ s.uWalk ++ [.explicit s.b] ++ s.bWalk ++ s.last.map Event.explicit
def Slice.middle (s : Slice A B) : Words :=
  s.uWalk.flatMap Event.kept ++ [s.b] ++ s.bWalk.flatMap Event.kept

structure Matched (t : Cache) (g : ComponentChecks A B) (s : Slice A B) : Prop where
  headlen : s.h.length = 271
  headOK : validHead s.h = true
  first : Walk t (g.machines s.h) s.uWalk s.a
  cap : unified s.h + s.b.toNat ≤ 4095
  second : Walk t (g.blake s.h s.a s.b) s.bWalk s.d
  memory : g.memory s.h s.a s.b s.d s.lo s.hi = true
  tailLen : s.xs.length = 64

theorem splitTerminal {es : List Event} {out : Receipt} {c : Checks}
    {g : ComponentChecks A B} {digest : Words → Digest}
    (w : Walk t (terminal g c digest) es out) :
    ∃ s, Matched t g s ∧ es = s.events ∧ finish c digest s.h s.b s.xs = some out := by
  unfold terminal at w
  obtain ⟨h,rest,len,rfl,w1⟩ := splitRead w
  obtain ⟨head,w2⟩ := splitGuard w1
  obtain ⟨a,uWalk,_,rfl,first,w3⟩ := splitBind w2
  cases w3 with
  | @explicit _ b _ _ _ valid w4 =>
    obtain ⟨d,bWalk,_,rfl,second,w5⟩ := splitBind w4
    obtain ⟨z,_,_,rfl,w6⟩ := splitRead w5
    obtain ⟨hz,w7⟩ := splitGuard w6
    have heq : z = List.replicate 5 0 := eq_of_beq hz
    subst z
    cases w7 with
    | @explicit _ lo _ _ _ _ w8 =>
      cases w8 with
      | @explicit _ hi _ _ _ _ w9 =>
        obtain ⟨mem,w10⟩ := splitGuard w9
        obtain ⟨xs,_,n,rfl,w11⟩ := splitRead w10
        obtain ⟨ok,rfl⟩ := close_ok w11
        refine ⟨⟨h,a,uWalk,b,d,bWalk,lo,hi,xs⟩,
          ⟨len,head,first,of_decide_eq_true valid,second,mem,n⟩,?_,ok⟩
        simp [Slice.events,Slice.last]

theorem explicitKept (ws : Words) : (ws.map Event.explicit).flatMap Event.kept = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.map_cons,List.flatMap_cons,ih]; rfl

theorem retained (s : Slice A B) :
    s.events.flatMap Event.kept = s.h ++ s.middle ++ s.last := by
  simp only [Slice.events,Slice.middle,List.flatMap_append,explicitKept,List.append_assoc]
  rfl

/-- A conditional link. The last premise interprets exactly the successful
machine and memory checks as the intended local relation for that occurrence.
No child admission, extraction, hash injectivity or pair shape is assumed. -/
theorem accepted {g : ComponentChecks A B} {c : Checks} {digest : Words → Digest}
    {wire : NC4.Wire.Bytes} {rec : NC4.Sidecar.Receipt Receipt} {r n : Nat}
    (run : NC4.Wire.verify t (terminal g c digest) wire = some rec)
    (core : coreProfile rec.answer r n)
    (corresponds : ∀ s, Matched t g s → rec.events = s.events →
      c.verified (.loop (r-1)) (layer digest s.h s.b) (some (child s.h)) (child s.h).statement) :
    ∃ s, Matched t g s ∧ rec.events = s.events ∧
      rec.retained = s.h ++ s.middle ++ s.last ∧ s.last.length = 71 ∧
      wire = NC4.Wire.frame rec.retained ∧
      Link c rec.answer (child s.h) (prev (r-1)) (layer digest s.h s.b)
        (image s.xs) (unified s.h + s.b.toNat) n := by
  obtain ⟨bytes,_,_,replayed⟩ := NC4.Wire.verify_iff.mp run
  obtain ⟨w,_,_,_⟩ := (NC4.Sidecar.accepted _ _ _ _ _).mp replayed
  obtain ⟨s,ok,events,done⟩ := splitTerminal w
  exact ⟨s,ok,events,by rw [NC4.Sidecar.Receipt.retained,events,retained],
    by simp [Slice.last,ok.tailLen],bytes,endLink ok.headOK ok.cap done core (corresponds s ok events)⟩

/-- Before interpreting the components, the two explicit regions and the
true cursor of the BLAKE count follow from the modeled byte-level acceptance
alone. In particular, the 64 preimage words are the last 64 retained words. -/
theorem splitWire {g : ComponentChecks A B} {c : Checks} {digest : Words → Digest}
    {wire : NC4.Wire.Bytes} {rec : NC4.Sidecar.Receipt Receipt}
    (run : NC4.Wire.verify t (terminal g c digest) wire = some rec) :
    ∃ s, Matched t g s ∧ rec.events = s.events ∧
      rec.retained = s.h ++ s.middle ++ s.last ∧
      rec.retained.take 271 = s.h ∧ s.last.length = 71 ∧
      rec.retained.drop (rec.retained.length - 71) = s.last ∧
      rec.retained.drop (rec.retained.length - 64) = s.xs ∧
      rec.retained[271 + (s.uWalk.flatMap Event.kept).length]? = some s.b ∧
      finish c digest s.h s.b s.xs = some rec.answer := by
  obtain ⟨_,_,_,replayed⟩ := NC4.Wire.verify_iff.mp run
  obtain ⟨w,_,_,_⟩ := (NC4.Sidecar.accepted _ _ _ _ _).mp replayed
  obtain ⟨s,ok,events,done⟩ := splitTerminal w
  have eq : rec.retained = s.h ++ s.middle ++ s.last := by
    rw [NC4.Sidecar.Receipt.retained,events,retained]
  have len : s.last.length = 71 := by simp [Slice.last,ok.tailLen]
  refine ⟨s,ok,events,eq,?_,len,?_,?_,?_,done⟩
  · rw [eq,List.append_assoc,← ok.headlen,List.take_left]
  · rw [eq,List.length_append,len,Nat.add_sub_cancel,List.drop_left]
  · rw [eq,Slice.last,← List.append_assoc,List.length_append,ok.tailLen,
        Nat.add_sub_cancel,List.drop_left]
  · rw [eq,Slice.middle,← List.append_assoc,← List.append_assoc,List.append_assoc,
        List.append_assoc,← ok.headlen,← List.length_append,List.getElem?_append_right (Nat.le_refl _)]
    simp

/-- Count the final machine instances and BLAKE calls once. The folded I/T
count is absent and the two counts need not both equal one. -/
theorem exactCount {s : Slice A B} {c : Checks} {digest : Words → Digest}
    {out : Receipt} {r n : Nat}
    (link : Link c out (child s.h) (prev (r-1)) (layer digest s.h s.b)
        (image s.xs) (unified s.h + s.b.toNat) n) :
    ∃ k, NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + unified s.h + s.b.toNat ∧ k < n ∧ n ≤ 4095 := by
  obtain ⟨_,k,decoded,less⟩ := link.descend
  obtain ⟨_,total,cap⟩ := NC1.inherit_spec link.meter decoded link.inherited
  rw [prev_state] at decoded
  simp [charges, layer] at total
  exact ⟨k,decoded,by omega,less,cap⟩

#print axioms splitRead
#print axioms splitBind
#print axioms localCounts
#print axioms prev_state
#print axioms prev_next
#print axioms layout
#print axioms acceptedState
#print axioms bill
#print axioms endLink
#print axioms close_ok
#print axioms splitGuard
#print axioms splitTerminal
#print axioms explicitKept
#print axioms retained
#print axioms accepted
#print axioms splitWire
#print axioms exactCount
end RetainedEpilogue
