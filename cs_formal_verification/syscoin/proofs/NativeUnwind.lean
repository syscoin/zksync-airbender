import NativeChain
set_option autoImplicit false

/-!
SYSCOIN. Unwind a final receipt without assuming a recursively valid chain.
An admitted receipt is a public output of a successful local verifier invocation
in a supplied projection of a fixed run. Opening one receipt must expose that invocation's checks and,
for a verifier program, another admitted receipt. This is the one-layer
extraction obligation, not a consequence of decoding a counter. The same
invocation must supply the statement, child, image and component bins.
-/

namespace NativeChain

variable {c : Checks} {out child : Receipt}
  {s : Stage} {ls : List Layer} {seen : List Image}

theorem state_injective {u v : Stage} (h : u.state = v.state) : u = v := by
  cases u <;> cases v <;> simp [Stage.state, NC1.start] at h ⊢ <;> assumption

/-- A single verifier invocation. No recursive validity premise. -/
structure Link (c : Checks) (out child : Receipt) (s : Stage) (l : Layer)
    (recovered : Image) (n total : Nat) : Prop where
  layout : shape s.next l
  verified : c.verified s.next l (some child) out.statement
  carried : out.statement = child.statement
  got : c.hash recovered = child.digest
  present : recovered.app ≠ blank
  same : repeatOK s recovered l.program
  meter : NC1.scan 4095 0 (charges l) = some n
  inherited : NC1.inherit n child.wire = some (s.state,total)
  finished : NC1.finish s.next.state total = some out.wire
  sent : out.digest = c.hash (record s recovered l.program)

/-- Each occurrence in the proposed extraction has its own key. Two calls
with the same register values need not have the same opening. -/
inductive Entry (K : Type) where
  | base (l : Layer) (n : Nat)
  | parent (inner : K) (s : Stage) (l : Layer) (image : Image) (n total : Nat)
  | absent

structure Projection (K : Type) where
  receipt : K → Receipt
  admitted : K → Prop
  entry : K → Entry K

variable {K : Type} {p : Projection K} {root node : K}

inductive Opens (c : Checks) (p : Projection K) (node : K) : Prop where
  | base {l : Layer} {n : Nat} (read : p.entry node = .base l n)
      (layout : shape .app l)
      (verified : c.verified .app l none (p.receipt node).statement)
      (meter : NC1.scan 4095 0 (charges l) = some n)
      (finished : NC1.finish NC1.start n = some (p.receipt node).wire)
      (sent : (p.receipt node).digest = c.hash (begin l.program))
  | parent {child : K} {s : Stage} {l : Layer} {i : Image} {n total : Nat}
      (read : p.entry node = .parent child s l i n total)
      (link : Link c (p.receipt node) (p.receipt child) s l i n total)
      (inner : p.admitted child)

def images (p : Projection K) : Nat → K → List Image
  | 0, _ => []
  | fuel+1, node => match p.entry node with
    | .absent => []
    | .base l _ => [begin l.program]
    | .parent child s l i _ _ => record s i l.program :: i :: images p fuel child

/-- Preserve the occurrence-specific bin counts, even when program IDs repeat. -/
def layers (p : Projection K) : Nat → K → List Layer
  | 0, _ => []
  | fuel+1, node => match p.entry node with
    | .absent => []
    | .base l _ => [l]
    | .parent child _ l _ _ _ => l :: layers p fuel child

def atDepth (p : Projection K) : Nat → K → Option K
  | 0, node => some node
  | k+1, node => do
      let prior ← atDepth p k node
      let .parent child _ _ _ _ _ := p.entry prior | none
      some child

variable {l : Layer} {i : Image} {n total : Nat}

/-- The decoded child is determined by inherit. The charge must strictly
decrease even on a repeated unified program. -/
theorem Link.descend (h : Link c out child s l i n total) :
    NC1.decode out.wire = some (s.next.state, total) ∧
    ∃ k, NC1.decode child.wire = some (s.state, k) ∧ k < total := by
  cases hc : NC1.decode child.wire with
  | none => have := h.inherited; simp [NC1.inherit, hc] at this
  | some pair =>
    obtain ⟨r,k⟩ := pair
    obtain ⟨eq, charge, le⟩ := NC1.inherit_spec h.meter hc h.inherited
    have pos := h.layout.positive
    exact ⟨(NC1.finish_spec le).mp h.finished, k, by rw [eq], by omega⟩

/-- A valid prefix of the supplied projection, starting at this specific root. -/
inductive Below (c : Checks) (p : Projection K) (root : K) : Nat → K → Prop where
  | top (a : p.admitted root) : Below c p root 0 root
  | step {node child : K} {s : Stage} {l : Layer} {i : Image} {n total k : Nat}
      (prior : Below c p root k node) (read : p.entry node = .parent child s l i n total)
      (link : Link c (p.receipt node) (p.receipt child) s l i n total)
      (inner : p.admitted child) : Below c p root (k+1) child

variable {d : Nat} {r : NC1.Regs} {count : Nat}

theorem Below.current (path : Below c p root d node) :
    atDepth p d root = some node := by
  induction path with
  | top => rfl
  | step _ read _ _ ih => simp [atDepth, ih, read]

theorem Below.progress (path : Below c p root d node)
    (hc : NC1.decode (p.receipt node).wire = some (r,count)) :
    p.admitted node ∧ (p.receipt root).statement = (p.receipt node).statement ∧
    ∃ top m, NC1.decode (p.receipt root).wire = some (top,m) ∧
      NC1.depth top = NC1.depth r + d ∧ count + d ≤ m := by
  induction path generalizing r count with
  | top a => exact ⟨a,rfl,r,count,hc,rfl,Nat.le_refl _⟩
  | @step parent child s l i n total k prior _ link a ih =>
    obtain ⟨par, b, q, lt⟩ := link.descend
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans q))
    obtain ⟨_,eq,top,m,dec,depth,bound⟩ := ih par
    have step := (advance_meter s).depth_step
    exact ⟨a,eq.trans link.carried,top,m,dec,by omega,by omega⟩

def Missing (c : Checks) (p : Projection K) (root : K) : Prop :=
  ∃ d node, Below c p root d node ∧ d < 10 ∧ atDepth p d root = some node ∧
    (p.receipt root).statement = (p.receipt node).statement ∧
    p.admitted node ∧ ¬ Opens c p node

/-- Induction on available depth, starting at the decoded depth limit.
The caller supplies neither an Accepted chain nor any list of layers. -/
theorem unwind (a : p.admitted root) (hc : NC1.decode (p.receipt root).wire = some (r,count))
    (ok : ¬ Missing c p root) :
    ∃ s, Accepted c s (layers p 10 root) (p.receipt root) (images p 10 root) := by
  have go : ∀ fuel : Nat, ∀ {d node r count}, Below c p root d node →
      NC1.decode (p.receipt node).wire = some (r,count) → NC1.depth r ≤ fuel →
      ∃ s, Accepted c s (layers p fuel node) (p.receipt node) (images p fuel node) := by
    intro fuel
    induction fuel with
    | zero =>
      intro d node r count path dec le
      have pos : 0 < NC1.depth r := by unfold NC1.depth; omega
      omega
    | succ fuel ih =>
      intro d node r count path dec le
      obtain ⟨adm,eq,top,m,recorded,depth,_⟩ := path.progress dec
      have cap := ((NC1.decode_spec ..).mp recorded).2.2.1
      have pos : 0 < NC1.depth r := by unfold NC1.depth; omega
      have o : Opens c p node := by
        apply Classical.byContradiction
        exact fun bad => ok ⟨d,node,path,by omega,path.current,eq,adm,bad⟩
      cases o with
      | base read layout verified meter finished sent =>
        simp only [layers, images, read]
        exact ⟨_,.app layout verified meter finished sent⟩
      | @parent child s l i n total read link inner =>
        obtain ⟨par, k, q, _⟩ := link.descend
        obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (dec.symm.trans par))
        have step := (advance_meter s).depth_step
        obtain ⟨t,prior⟩ := ih (.step path read link inner) q (by omega)
        have same := state_injective (Prod.mk.inj (Option.some.inj (prior.decoded.symm.trans q))).1
        subst t
        simp only [layers, images, read]
        exact ⟨_,.step prior link.layout link.verified link.carried link.got link.present
          link.same link.meter link.inherited link.finished link.sent⟩
  exact go 10 (.top a) hc (((NC1.decode_spec ..).mp hc).2.2.1)

theorem Accepted.image_count (a : Accepted c s ls out seen) :
    seen.length + 1 = 2 * ls.length := by
  induction a with
  | app => rfl
  | step _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons] at *
    omega

/-- At most 20 image positions for this projection, including the trusted
image. This is not a bound on total hash queries. -/
def Collision (c : Checks) (approved : Image) (p : Projection K) (root : K) : Prop :=
  let scope := approved :: images p 10 root
  scope.length ≤ 20 ∧ ∃ x ∈ scope, ∃ y ∈ scope, c.hash x = c.hash y ∧ x ≠ y

def Complete (c : Checks) (approved : Image) (p : Projection K) (root : K)
    (artifact : NC1.Regs) (count : Nat) : Prop :=
  ∃ t, Accepted c t (layers p 10 root) (p.receipt root) (images p 10 root) ∧
    Binds c (approved :: images p 10 root) ∧
    Accounted approved artifact count (layers p 10 root) (p.receipt root)

/-- The alternatives concern the same projection, root and public claim. -/
theorem outer_alternatives {app unrolled bridge unified claim : Digest} {artifact : NC1.Regs}
    (a : p.admitted root)
    (expected : (p.receipt root).digest = c.hash (trusted app unrolled bridge unified))
    (statement : (p.receipt root).statement = claim)
    (counter : NC1.decode (p.receipt root).wire = some (r,count))
    (profile : matchesProfile artifact r) :
    Missing c p root ∨ Collision c (trusted app unrolled bridge unified) p root ∨
    (BaseChecked c app claim ∧ Complete c (trusted app unrolled bridge unified) p root artifact count) := by
  by_cases miss : Missing c p root
  · exact Or.inl miss
  obtain ⟨t,chain⟩ := unwind a counter miss
  by_cases bind : Binds c (trusted app unrolled bridge unified :: images p 10 root)
  · obtain ⟨base, account⟩ := accepted_outer (valid := fun _ => BaseChecked c app)
      chain bind expected statement counter profile (fun _ b => b) (fun _ _ _ _ _ _ b => b)
    exact Or.inr (.inr ⟨base, t, chain, bind, account⟩)
  right; left
  have depth := chain.depth
  have eq := (Prod.mk.inj (Option.some.inj (chain.decoded.symm.trans counter))).1
  have cap := ((NC1.decode_spec ..).mp counter).2.2.1
  rw [← eq, depth] at cap
  have size := chain.image_count
  refine ⟨by rw [List.length_cons]; omega, ?_⟩
  apply Classical.byContradiction
  exact fun noPair => bind fun x hx y hy e =>
    Classical.byContradiction fun ne => noPair ⟨x,hx,y,hy,e,ne⟩

/-- Base soundness and local opening and binding obligations suffice at
every allowed depth. No cryptographic probability is inferred. -/
theorem from_final {app unrolled bridge unified claim : Digest} {artifact : NC1.Regs}
    {valid : Digest → Prop} (a : p.admitted root)
    (expected : (p.receipt root).digest = c.hash (trusted app unrolled bridge unified))
    (statement : (p.receipt root).statement = claim)
    (counter : NC1.decode (p.receipt root).wire = some (r,count))
    (profile : matchesProfile artifact r)
    (opened : ¬ Missing c p root)
    (binding : ¬ Collision c (trusted app unrolled bridge unified) p root)
    (base : BaseChecked c app claim → valid claim) :
    valid claim ∧ Complete c (trusted app unrolled bridge unified) p root artifact count := by
  rcases outer_alternatives a expected statement counter profile with missing | collision | good
  · exact (opened missing).elim
  · exact (binding collision).elim
  · exact ⟨base good.1, good.2⟩

#print axioms state_injective
#print axioms Link.descend
#print axioms Below.current
#print axioms Below.progress
#print axioms unwind
#print axioms Accepted.image_count
#print axioms outer_alternatives
#print axioms from_final

end NativeChain
