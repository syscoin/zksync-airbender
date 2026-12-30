import NativeWorkCommitmentBook

/-!
Join the producer's owner snapshots and the reservations in their original
order. The IDs come from a single capture. They are distinct from packet
occurrences, and a reserved ID may never have produced a sealed snapshot.
An explicit absent reference occupies a position. Unused snapshots remain
in the input. The commitment book checks the selected packets separately.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open CPU.Bridge.Sequence

def ownersOK (ids : List (Option Nat)) (os : Roles) : Bool :=
  ids == os.map (Option.map Boundary.owner)

theorem owner_start
    {s : Scope} {t : Observed.Capture} {os : Roles}
    {es : List Entry} {ids : List (Option Nat)}
    {i k : Nat}
    (h : build s t os = some es)
    (ok : ownersOK ids os = true)
    (atI : ids[i]? = some (some k)) :
    (∃ e ∈ es, e.use.anchor.start = i ∧
      e.use.anchor.ticket = ticket t i ∧
      e.use.read t = some e.job) ∧
    ∀ d ∈ s.jobs, i ∈ handles d es ↔ d.owner = k := by
  unfold ownersOK at ok
  rw [beq_iff_eq.mp ok, List.getElem?_map] at atI
  obtain ⟨o,ho,ko⟩ := Option.map_eq_some_iff.mp atI
  obtain ⟨b,ob,bk⟩ := Option.map_eq_some_iff.mp ko
  rw [ob] at ho
  obtain ⟨e,he,_,rd⟩ := find_entry h ho
  refine ⟨⟨e,he,resolved (built h).1 (built h).2.1 rd⟩,?_⟩
  intro d hd
  rw [(accounting h hd).2.2.1 i]
  constructor
  · rintro ⟨b',ht,eq⟩
    have same : b' = b :=
      Option.some.inj (Option.some.inj (ht.symm.trans ho))
    subst b'
    exact eq.symm.trans bk
  · intro eq
    exact ⟨b,ho,bk.trans eq.symm⟩

namespace Registration

def fetch (k : Nat) : List Boundary → Option Boundary
  | [] => none
  | b :: bs =>
    if b.owner = k then some b else fetch k bs

variable {bs : List Boundary} {b : Boundary} {k upper : Nat}
  {ids : List (Option Nat)} {os : Roles}
  {t : Observed.Capture}

theorem fetch_iff (nd : (bs.map Boundary.owner).Nodup) :
    fetch k bs = some b ↔ b ∈ bs ∧ b.owner = k := by
  induction bs with
  | nil => simp [fetch]
  | cons a bs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [fetch,List.mem_cons]
    by_cases e : a.owner = k
    · rw [ite_eq_left e,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Or.inl rfl,e⟩
      · rintro ⟨m,q⟩
        exact (m.resolve_right (fun n =>
          nd.1 (List.mem_map.mpr
            ⟨b,n,q.trans e.symm⟩))).symm
    · rw [ite_eq_right e,ih nd.2]
      constructor
      · rintro ⟨m,q⟩
        exact ⟨Or.inr m,q⟩
      · rintro ⟨m,q⟩
        exact ⟨m.resolve_left (fun ba =>
          e ((congrArg Boundary.owner ba).symm.trans q)),q⟩

def expand (bs : List Boundary) (x : Option Nat) :
    Option Boundary :=
  x.bind (fun k => fetch k bs)

/-- upper is the exclusive producer-side owner-ID bound.
    Keep every start position, including explicit None entries. -/
def attach (upper : Nat) (t : Observed.Capture)
    (bs : List Boundary) (ids : List (Option Nat)) :
    Option Roles :=
  let keys := bs.map Boundary.owner
  if decide (ids.length = t.starts.length ∧ keys.Nodup) &&
      keys.all (fun k => decide (k < upper)) &&
      (ids.filterMap id).all (fun k => decide (k ∈ keys))
  then some (ids.map (expand bs))
  else none

theorem attach_iff :
    attach upper t bs ids = some os ↔
      ids.length = t.starts.length ∧
      (bs.map Boundary.owner).Nodup ∧
      (∀ k ∈ bs.map Boundary.owner, k < upper) ∧
      (∀ k ∈ ids.filterMap id, k ∈ bs.map Boundary.owner) ∧
      ids.map (expand bs) = os := by
  simp only [attach,Option.ite_none_right_eq_some,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Option.some.injEq,and_assoc]

theorem bridge (h : attach upper t bs ids = some os) :
    os.length = t.starts.length ∧
    ownersOK ids os = true ∧
    (∀ i : Nat, os[i]? = some none ↔ ids[i]? = some none) ∧
    ∀ i k : Nat, ids[i]? = some (some k) →
      k < upper ∧
      ∃ b ∈ bs, b.owner = k ∧
        os[i]? = some (some b) ∧
        ∀ c ∈ bs, c.owner = k → c = b := by
  obtain ⟨len,nd,range,closed,eq⟩ := attach_iff.mp h

  have hit (k : Nat) (m : some k ∈ ids) :
      k < upper ∧
      ∃ b ∈ bs, b.owner = k ∧ fetch k bs = some b := by
    have key := closed k
      (List.mem_filterMap.mpr ⟨some k,m,rfl⟩)
    obtain ⟨b,hb,bk⟩ := List.mem_map.mp key
    exact ⟨range k key,b,hb,bk,
      (fetch_iff nd).mpr ⟨hb,bk⟩⟩

  have back : ids = os.map (Option.map Boundary.owner) := by
    rw [← eq,List.map_map]
    symm
    trans ids.map id
    · apply List.map_congr_left
      intro x hx
      cases x with
      | none => rfl
      | some k =>
        obtain ⟨_,b,_,bk,f⟩ := hit k hx
        change (fetch k bs).map Boundary.owner = some k
        rw [f,Option.map_some,bk]
    · simp

  refine ⟨by rw [← eq,List.length_map,len],
    beq_iff_eq.mpr back,?_,?_⟩
  · intro i
    constructor
    · intro z
      rw [back,List.getElem?_map,z]
      rfl
    · intro z
      rw [← eq,List.getElem?_map,z]
      rfl
  · intro i k tag
    obtain ⟨lt,b,hb,bk,f⟩ :=
      hit k (List.mem_of_getElem? tag)
    refine ⟨lt,b,hb,bk,?_,?_⟩
    · rw [← eq,List.getElem?_map,tag]
      exact congrArg some f
    · intro c hc ck
      have g : fetch k bs = some c :=
        (fetch_iff nd).mpr ⟨hc,ck⟩
      exact Option.some.inj (g.symm.trans f)

open ChunkEvidence

/-- Each named delivery is joined by owner ID at an absolute start.
The checker reads the packets for its own occurrence even when another
delivery has the same flat cap. Unfinished starts require no report. -/
theorem delivery {s : Scope} {es : List Entry} {i : Nat} {d : Delivery}
    (attached : attach upper t bs ids = some os)
    (builtBook : build s t os = some es)
    (atI : ids[i]? = some (some k)) (member : d ∈ s.jobs) (owner : d.owner = k) :
    t.obs[ticket t i]? = some (.start i) ∧ t.obs.count (.start i) = 1 ∧
    k < upper ∧ (∃ b ∈ bs, b.owner = k ∧ os[i]? = some (some b)) ∧
    ∃ e ∈ es, e.use.anchor.start = i ∧
      e.use.anchor.pair.which d.plan.unified = d.id ∧
      d.plan = standardPlan e.use.anchor.pair d.plan.unified ∧
      e.use.read t = some e.job ∧
      let a := piece e.job d.plan.unified
      project d.id s.packets = d.plan.encode a ∧
      a.tape.check d.plan.unified = true ∧
      d.cosets = splitCap d.plan.unified a.cap ∧ d.flat = a.cap := by
  obtain ⟨_,ok,_,read⟩ := bridge attached
  obtain ⟨lt,b,hb,bk,hit,_⟩ := read i k atI
  have n := (List.getElem?_eq_some_iff.mp atI).choose
  rw [(attach_iff.mp attached).1] at n
  obtain ⟨a,_,c⟩ := located (built builtBook).2.1 n
  exact ⟨a,c,lt,⟨b,hb,bk,hit⟩,
    dispatch builtBook member (((owner_start builtBook ok atI).2 d member).mpr owner)⟩

end Registration

#print axioms owner_start
#print axioms Registration.fetch_iff
#print axioms Registration.attach_iff
#print axioms Registration.bridge
#print axioms Registration.delivery
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
