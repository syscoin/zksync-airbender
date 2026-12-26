import NativeEpilogueBoundary

/-!
The retained final program supplies its own local checks. Only the selected
inner invocation and its ancestors have to be opened in a projection.
No projection root is assumed to represent the observed outer call.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace RetainedEpilogue.Root
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words Event)
open NC4.Sidecar.Setup (Cache)
variable {A B K : Type} {t : Cache} {g : ComponentChecks A B}
    {c : Checks} {p : Projection K} {digest : Words → Digest} {out : Receipt}

/-- Only the last check will come from the right. In particular, observed
loop-stage events cannot stand in for checking an application. -/
def join (c o : Checks) : Checks :=
  ⟨c.hash, fun st l ch x => c.verified st l ch x ∨ o.verified st l ch x⟩

private theorem liftPrior (o : Checks) {st : Stage} {ls : List Layer} {seen : List Image}
    (a : Accepted c st ls out seen) : Accepted (join c o) st ls out seen := by
  induction a with
  | app layout checked meter fin sent => exact .app layout (.inl checked) meter fin sent
  | step _ layout checked carried got present same meter inherited fin sent ih =>
    exact .step ih layout (.inl checked) carried got present same meter inherited fin sent

private theorem baseOnly {e : List Event} {j : Nat} {app x : Digest}
    (b : BaseChecked (join c (observed t g c.hash digest e j)) app x) :
    BaseChecked c app x := by
  obtain ⟨l,program,layout,ok⟩ := b
  rcases ok with ok | ⟨_,_,_,impossible,_⟩
  · exact ⟨l,program,layout,ok⟩
  · cases impossible

theorem observedLink {wire carrier : NC4.Wire.Bytes} {keccak : Keccak}
    {tr : NC4.Sidecar.Receipt Receipt}
    (source : checked t (terminal g c digest) keccak wire carrier tr) :
    ∃ s r n k, Matched t g s ∧ tr.events = s.events ∧
      tr.retained = s.h ++ s.middle ++ s.last ∧ coreProfile tr.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + unified s.h + s.b.toNat ∧ k < n ∧ n ≤ 4095 ∧
      Link (observed t g c.hash digest tr.events (r-1)) tr.answer (child s.h)
        (prev (r-1)) (layer digest s.h s.b) (image s.xs) (unified s.h + s.b.toNat) n := by
  obtain ⟨rounds,m,_,first⟩ := source.2.1
  let trace := observed t g c.hash digest tr.events (rounds-1)
  obtain ⟨s,r,n,k,ok,events,kept,core,kd,total,lt,cap,_,_,_,make⟩ :=
    fromChecked (c := trace) (t := t) (g := g) (digest := digest)
      (wire := wire) (carrier := carrier) (keccak := keccak) (rec := tr) source
  have same := (Prod.mk.inj (Option.some.inj (first.symm.trans core.2))).1
  have he : rounds = r := congrArg NC1.Regs.unified same
  subst r
  exact ⟨s,rounds,n,k,ok,events,kept,core,kd,total,lt,cap,
    make ⟨s,ok,events,rfl,rfl,rfl,rfl⟩⟩

private theorem finishStep {app unr bridge uni claim : Digest}
    {r n : Nat} {e : List Event} {s : Slice A B} {node : K}
    (core : coreProfile out r n)
    (expected : out.digest = c.hash (trusted app unr bridge uni))
    (statement : out.statement = claim)
    (link : Link (observed t g c.hash digest e (r-1)) out (child s.h)
       (prev (r-1)) (layer digest s.h s.b) (image s.xs) (unified s.h + s.b.toNat) n)
    (start : p.admitted node)
    (agrees : p.receipt node = child s.h)
    (opened : ¬ Missing c p node) :
    let ix := record (prev (r-1)) (image s.xs) (program digest s.h)
    let scope := trusted app unr bridge uni :: ix :: image s.xs :: images p 10 node
    (scope.length ≤ 20 ∧ ∃ x ∈ scope, ∃ y ∈ scope, c.hash x = c.hash y ∧ x ≠ y) ∨
    (BaseChecked c app claim ∧ Binds c scope ∧
     Accepted c (prev (r-1)) (layers p 10 node) (child s.h) (images p 10 node) ∧
     Accounted (trusted app unr bridge uni) ⟨0,r,0,3⟩ n
       (layer digest s.h s.b :: layers p 10 node) out) := by
  intro ix scope
  obtain ⟨_,k,childDec,_⟩ := link.descend
  have dec := childDec
  rw [← agrees] at dec
  obtain ⟨st,prior⟩ := unwind start dec opened
  rw [agrees] at prior
  have same : st = prev (r-1) :=
    state_injective (Prod.mk.inj (Option.some.inj (prior.decoded.symm.trans childDec))).1
  subst st
  let trace := observed t g c.hash digest e (r-1)
  have chain : Accepted (join c trace) (prev (r-1)).next
      (layer digest s.h s.b :: layers p 10 node) out (ix :: image s.xs :: images p 10 node) :=
    .step (liftPrior trace prior) link.layout (.inr link.verified) link.carried link.got
      link.present link.same link.meter link.inherited link.finished link.sent
  by_cases bind : Binds c scope
  · have profile : matchesProfile ⟨0,r,0,3⟩ ⟨0,r,0,3⟩ :=
      ⟨rfl, by simp [Nat.max_eq_left core.1]⟩
    obtain ⟨base,account⟩ := accepted_outer (valid := fun _ => BaseChecked c app)
      (app := app) (unrolled := unr) (bridge := bridge) (unified := uni)
      chain bind expected statement core.2 profile (fun _ b => baseOnly b)
      (fun _ _ _ _ _ _ b => b)
    exact .inr ⟨base,bind,prior,account⟩
  left
  have depth := chain.depth
  have eq := (Prod.mk.inj (Option.some.inj (chain.decoded.symm.trans core.2))).1
  have cap := ((NC1.decode_spec ..).mp core.2).2.2.1
  rw [← eq, depth] at cap
  have size := chain.image_count
  refine ⟨by unfold scope; rw [List.length_cons]; omega, ?_⟩
  apply Classical.byContradiction
  exact fun noPair => bind fun x hx y hy e' =>
    Classical.byContradiction fun ne => noPair ⟨x,hx,y,hy,e',ne⟩

/-- The selector chooses a particular occurrence for this exact outer run.
A matching register tuple on a different occurrence is never substituted.
It remains the extractor's obligation to produce the correct occurrence. -/
def Selected (p : Projection K) (atChild : Option K) (s : Slice A B) (node : K) : Prop :=
  atChild = some node ∧ p.admitted node ∧ p.receipt node = child s.h

def path (p : Projection K) (node : K) (digest : Words → Digest) (s : Slice A B) :=
  layer digest s.h s.b :: layers p 10 node

def scope (p : Projection K) (node : K) (digest : Words → Digest) (s : Slice A B)
    (approved : Image) (r : Nat) :=
  approved :: record (prev (r-1)) (image s.xs) (program digest s.h) ::
    image s.xs :: images p 10 node

def exactCharge (c : Checks) (p : Projection K) (node : K) (digest : Words → Digest)
    (s : Slice A B) (approved : Image) (r n : Nat) (out : Receipt) : Prop :=
  Binds c (scope p node digest s approved r) ∧
  Accepted c (prev (r-1)) (layers p 10 node) (child s.h) (images p 10 node) ∧
  Accounted approved ⟨0,r,0,3⟩ n (path p node digest s) out

/-- The alternatives refer to this exact call, including the retained bytes,
both local walks, the decoded child and the proposed occurrence of that child.
The bound on image positions concerns this path, not the entire transcript. -/
theorem fromWireChild {wire carrier : NC4.Wire.Bytes} {keccak : Keccak}
    {tr : NC4.Sidecar.Receipt Receipt} {app unr bridge uni claim : Digest}
    (p : Projection K) (select : Slice A B → Option K)
    (source : checked t (terminal g c digest) keccak wire carrier tr)
    (expected : tr.answer.digest = c.hash (trusted app unr bridge uni))
    (statement : tr.answer.statement = claim) :
    ∃ s r n k, Matched t g s ∧ tr.events = s.events ∧
      tr.retained = s.h ++ s.middle ++ s.last ∧ coreProfile tr.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + unified s.h + s.b.toNat ∧ k < n ∧ n ≤ 4095 ∧
      Link (observed t g c.hash digest tr.events (r-1)) tr.answer (child s.h)
        (prev (r-1)) (layer digest s.h s.b) (image s.xs) (unified s.h + s.b.toNat) n ∧
      ((¬ ∃ node, Selected p (select s) s node) ∨
        ∃ node, Selected p (select s) s node ∧
          (Missing c p node ∨
           (let xs := scope p node digest s (trusted app unr bridge uni) r
            xs.length ≤ 20 ∧ ∃ x ∈ xs, ∃ y ∈ xs, c.hash x = c.hash y ∧ x ≠ y) ∨
           (BaseChecked c app claim ∧
            exactCharge c p node digest s (trusted app unr bridge uni) r n tr.answer))) := by
  obtain ⟨s,r,n,k,ok,events,kept,core,kd,total,lt,cap,link⟩ := observedLink source
  refine ⟨s,r,n,k,ok,events,kept,core,kd,total,lt,cap,link,?_⟩
  by_cases a : ∃ node, Selected p (select s) s node
  · obtain ⟨node,selected⟩ := a
    refine .inr ⟨node,selected,?_⟩
    by_cases m : Missing c p node
    · exact .inl m
    exact .inr (finishStep (s := s) core expected statement link selected.2.1 selected.2.2 m)
  · exact .inl a

#print axioms fromWireChild
#print axioms observedLink
end RetainedEpilogue.Root
