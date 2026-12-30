import NativeWorkAppDenseWorkers

/-!
A winner reported by a completed standalone worker run has an actual
passing issue and a unique occurrence. The worker sees one word.
The later full digest has the same seed and the same two nonce limbs.
These statements concern the work interface for this fixed replay,
independently of the order in which the two workers finish.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWinners
open RetainedEpilogue.Unified
open NC4.Sidecar (Words Word)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation Event Op)
open DenseWorkers (Job State Pool Lane Status move done Holds)
open ProbePacket (Packet)
attribute [local irreducible] Blake.hashes Statement.hash

def Passed (os : List Observation) (k n : Nat) :=
  ∃ p : Packet, .work (.probe k p) ∈ os ∧ p.value = n ∧ p.passed = true

def Member (os : List Observation) (k : Nat) (x : Lane) :=
  ∀ n, x.hit = some n → Passed os k n

structure Origin (os : List Observation) (k : Nat) (pool : Pool) : Prop where
  live : ∀ p ∈ pool.pending, Observation.work (.probe k p.2) ∈ os
  success : ∀ x ∈ pool.lanes, Member os k x

variable {os : List Observation} {k t : Nat} {j : Job} {p q : Pool}

theorem launch (os : List Observation) (k : Nat) (j : Job) : Origin os k j.initial := by
  constructor
  · simp [Job.initial]
  · intro x h
    have same := (List.mem_replicate.mp h).2
    rw [same]
    intro _ eq
    contradiction

private theorem put (good : Origin os k p) {x : Lane} (ok : Member os k x)
    (w : Nat) : ∀ y ∈ p.lanes.set w x, Member os k y := by
  intro y hit
  obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp hit
  rw [List.length_set] at lt
  have hs := List.getElem?_eq_some_iff.mpr ⟨by simpa only [List.length_set] using lt,eq⟩
  by_cases same : w = i
  · subst i
    rw [List.getElem?_set_self lt] at hs
    exact Option.some.inj hs ▸ ok
  · rw [List.getElem?_set_ne same] at hs
    exact good.success y (List.mem_of_getElem? hs)

theorem keep (good : Origin os k p) {op : Op} (here : .work op ∈ os)
    (ok : move j k t p op = some q) : Origin os k q := by
  cases op with
  | poll | publish =>
    simp only [move,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨x,read,_,_,out⟩ := ok
    cases out
    refine ⟨good.live,?_⟩
    apply put good
    exact good.success x (List.mem_of_getElem? read)
  | probe id r =>
    have idEq := (DenseWorkers.issued_at ok).1
    subst id
    simp only [move,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,out⟩ := ok
    cases out
    constructor
    · intro a mem
      rcases List.mem_cons.mp mem with rfl|prior
      · exact here
      · exact good.live a prior
    · apply put good
      intro _ eq
      contradiction
  | complete id =>
    simp only [move,Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨r,tail⟩,pop,_,_,_,_,out⟩ := ok
    have perm := Observed.pop_perm pop
    cases out
    constructor
    · exact fun a mem => good.live a (perm.mem_iff.mpr (List.mem_cons_of_mem _ mem))
    · apply put good
      intro n eq
      change (if r.passed then some r.value else none) = some n at eq
      split at eq <;> try contradiction
      rename_i passed
      exact ⟨r,good.live (id,r) (perm.mem_iff.mpr List.mem_cons_self),Option.some.inj eq,passed⟩


def Hits (os : List Observation) (k : Nat) (j : Job) :=
  ∀ n, some n ∈ j.passing → Passed os k n

theorem closing (h : Origin os k p) (ok : j.matches p = true) : Hits os k j := by
  simp only [Job.matches,Bool.and_eq_true,beq_iff_eq] at ok
  intro n mem
  rw [← ok.1.2] at mem
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
  exact h.success x hx n eq

def Tracks (os : List Observation) (js : List Job) (s : State) : Prop :=
  Holds js s ∧ (∀ i, i < s.sid → ∀ j, js[i]? = some j → Hits os i j) ∧
  match s.status with
    | .beginJob => True
    | .active pool => Origin os s.sid pool
    | _ => ∀ j, js[s.sid]? = some j → Hits os s.sid j

variable {s u : State} {js : List Job}

theorem tracks_step (inv : Tracks os js s) {o : Observation}
    (mem : o ∈ os) (ok : DenseWorkers.advance s o = some u) : Tracks os js u := by
  have hold := (DenseWorkers.advances ok).jobs js inv.1
  have cur := inv.2.2
  have prior := inv.2.1
  refine ⟨hold,?_⟩
  all_goals
    unfold DenseWorkers.advance at ok
    split at ok <;> try contradiction
    rename_i j tail rest
    split at ok <;> try contradiction
  · rename_i a st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,out⟩ := ok
    cases out
    exact ⟨prior,launch os s.sid j⟩
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,out⟩ := ok
    rw [st] at cur
    have kept := keep cur mem h
    cases op <;> cases out <;> exact ⟨prior,kept⟩
  · rename_i pool a st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,test,out⟩ := ok
    split at test <;> try contradiction
    rename_i h
    rw [st] at cur
    have ended := closing (j := j) cur (by simp only [Bool.and_eq_true] at h; exact h.2)
    cases out
    refine ⟨prior,?_⟩
    intro job hj
    have head : s.rest[0]? = some j := by rw [rest];rfl
    rw [show s.rest = _ from inv.1,List.getElem?_drop,Nat.add_zero,hj] at head
    cases head
    exact ended
  · rename_i a ws st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,out⟩ := ok
    cases out
    rw [st] at cur
    exact ⟨prior,cur⟩
  · rename_i a st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,out⟩ := ok
    cases out
    rw [st] at cur
    refine ⟨?_,trivial⟩
    intro i hi
    change i < s.sid+1 at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact prior i lt
    · exact cur

theorem tracks_run {xs : List Observation} (inv : Tracks os js s) (sub : xs ⊆ os)
    (ok : xs.foldlM DenseWorkers.advance s = some u) : Tracks os js u := by
  induction xs generalizing s with
  | nil =>
    cases Option.some.inj ok
    exact inv
  | cons o xs ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,h,tail⟩ := ok
    exact ih (tracks_step inv (sub List.mem_cons_self) h)
      (fun _ m => sub (List.mem_cons_of_mem _ m)) tail


def winner (j : Job) := Statement.packedNonce j.key.lo j.key.hi

theorem passing {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte}
    (ok : DenseWorkers.inputs f st ev = some js) (h : js[k]? = some j) :
    some (winner j) ∈ j.passing ∧
      j.digest = List.ofFn (Statement.workSeed j.seed j.key.lo j.key.hi) ∧
      j.seed = ⟨j.key.pre.toArray⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,atPos⟩ := DenseWorkers.inputs_index ok
  obtain ⟨⟨seed,digest,a,b,n,entry⟩,r,check,e,_,_,eq,valid⟩ := atPos k j h
  have key := Option.some.inj (eq.symm.trans entry)
  subst e
  simp only [DenseWhir.recordOK,decide_eq_true_eq] at valid
  obtain ⟨_,nonce,_,_,_,_,_,mem⟩ := valid
  rw [nonce] at mem
  exact ⟨mem,digest,seed⟩

theorem originates {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (finish : DenseWorkers.done u n = true) (h : js[k]? = some j) : Passed os k (winner j) := by
  have start : Tracks os js ({rest := js} : State) :=
    ⟨rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim,trivial⟩
  have track := tracks_run start (List.Subset.refl _) ok
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  rw [(DenseWorkers.inputs_index plan).2.2.2.1,← (DenseWorkers.closed finish).2.2.1] at lt
  exact track.2.1 k lt j h _ (passing plan h).1

def Occurs (os : List Observation) (k : Nat) (j : Job) (i : Nat) :=
  ∃ p : Packet, os[i]? = some (.work (.probe k p)) ∧ p.value = winner j

theorem once {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (finish : DenseWorkers.done u n = true) (h : js[k]? = some j) :
    ∃! i, Occurs os k j i := by
  obtain ⟨p,mem,eq,_⟩ := originates plan ok finish h
  obtain ⟨i,lt,atPos⟩ := List.mem_iff_getElem.mp mem
  have hit := List.getElem?_eq_some_iff.mpr ⟨lt,atPos⟩
  refine ⟨i,⟨p,hit,eq⟩,?_⟩
  rintro m ⟨q,hq,key⟩
  rcases Nat.lt_trichotomy m i with earlier|same|later
  · exact (DenseWorkers.same_search_distinct ok hq hit earlier (key.trans eq.symm)).elim
  · exact same
  · exact (DenseWorkers.same_search_distinct ok hit hq later (eq.trans key.symm)).elim

def digestOf : Observation → List Words
  | .digest _ d => [d]
  | _ => []

def pending (s : State) : List Words :=
  match s.status with
  | .waitReport => s.rest.tail.map Job.digest
  | _ => s.rest.map Job.digest

theorem digest_step {o : Observation} (ok : DenseWorkers.advance s o = some u) :
    pending s = digestOf o ++ pending u := by
  unfold DenseWorkers.advance at ok
  split at ok <;> try contradiction
  rename_i j tail rest
  split at ok <;> try contradiction
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rw [pending,st]
    rfl
  · rename_i pool op st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    rw [pending,st]
    cases op <;> cases eq <;> rfl
  · rename_i pool k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rw [pending,st]
    rfl
  · rename_i k ws st
    simp only [Bind.bind,pure,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨_,g,eq⟩ := ok
    split at g <;> try contradiction
    rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    cases eq
    simp only [pending,st,rest,digestOf,h.2,List.map_cons,List.tail_cons,List.cons_append,
      List.nil_append]
  · rename_i k st
    simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    rw [pending,st,rest]
    rfl

theorem digest_order {n : Nat} (ok : os.foldlM DenseWorkers.advance s = some u)
    (finish : DenseWorkers.done u n = true) : os.flatMap digestOf = pending s := by
  induction os generalizing s with
  | nil =>
    have eq : s = u := Option.some.inj (show some s = some u from ok)
    subst s
    obtain ⟨st,empty,_⟩ := DenseWorkers.closed finish
    rw [pending,st,empty]
    rfl
  | cons o os ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q,h,tail⟩ := ok
    rw [List.flatMap_cons,ih tail,digest_step h]


theorem limbs (p : Packet) (j : Job) (h : p.value = winner j) :
    p.lo = j.key.lo ∧ p.hi = j.key.hi := by
  have eq : SuffixWire.nonce p.lo p.hi = SuffixWire.nonce j.key.lo j.key.hi :=
    UInt64.toNat_inj.mp h
  obtain ⟨a,b⟩ := (SuffixWire.nonce_iff _ _ _).mp eq
  obtain ⟨x,y⟩ := (SuffixWire.nonce_iff _ _ _).mp
    (show SuffixWire.nonce j.key.lo j.key.hi = _ from rfl)
  exact ⟨a.symm.trans x,b.symm.trans y⟩

theorem same_answer {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (finish : DenseWorkers.done u n = true) (h : js[k]? = some j) :
    ∃ i p, os[i]? = some (.work (.probe k p)) ∧
      p.lo = j.key.lo ∧ p.hi = j.key.hi ∧ p.passed = true ∧
      (os.flatMap digestOf)[k]? = some (List.ofFn (Statement.workSeed j.seed p.lo p.hi)) ∧
      j.digest[0]? = some p.raw ∧
      (∀ m, Occurs os k j m → m = i) := by
  obtain ⟨p,mem,eq,pass⟩ := originates plan ok finish h
  obtain ⟨i,lt,atPos⟩ := List.mem_iff_getElem.mp mem
  have hit := List.getElem?_eq_some_iff.mpr ⟨lt,atPos⟩
  obtain ⟨job,hj,valid⟩ := DenseWorkers.probe_ordinal ok hit
  have sameJob : job = j := Option.some.inj (hj.symm.trans h)
  subst job
  have word := (DenseWorkers.valid_iff.mp valid).2.2.2.1
  obtain ⟨lo,hi⟩ := limbs p j eq
  have d := (passing plan hj).2.1
  refine ⟨i,p,hit,lo,hi,pass,?_,?_,?_⟩
  · have order : os.flatMap digestOf = js.map Job.digest := digest_order ok finish
    rw [order,List.getElem?_map,hj,Option.map_some,d,lo,hi]
  · rw [d,word,lo,hi,List.getElem?_ofFn]
    rfl
  · exact fun m hm => (once plan ok finish hj).unique hm ⟨p,hit,eq⟩

theorem all_winners {f : DenseWhir.State} {st ev bs : List NC4.Sparse.Byte}
    {r : ObservationWire.Stream}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finish : DenseWorkers.done u r.count = true) :
    ∃ os, ObservationWire.decode bs = some os ∧ js.length = 36 ∧
      os.flatMap digestOf = js.map Job.digest ∧
      ∀ k j, js[k]? = some j →
        ∃ i p, os[i]? = some (.work (.probe k p)) ∧
          p.lo = j.key.lo ∧ p.hi = j.key.hi ∧ p.passed = true ∧
          (os.flatMap digestOf)[k]? = some (List.ofFn (Statement.workSeed j.seed p.lo p.hi)) ∧
          j.digest[0]? = some p.raw ∧
          ∀ m, Occurs os k j m → m = i := by
  obtain ⟨os,decode,steps,_⟩ := DenseWorkers.exact_stream ok eof finish
  exact ⟨os,decode,(DenseWorkers.inputs_index plan).2.2.2.1,digest_order steps finish,
    fun _ _ h => same_answer plan steps finish h⟩


def IsWinner (js : List Job) (os : List Observation) (i : Nat) :=
  ∃ k j, js[k]? = some j ∧ Occurs os k j i

theorem ticket {i : Nat} {r : Packet} (hit : os[i]? = some (.work (.probe k r)))
    (t : Nat) : t+i ∈ (DenseWorkers.tickets t os).map Prod.fst := by
  induction os generalizing i t with
  | nil => simp at hit
  | cons o os ih =>
    rw [DenseWorkers.tickets,List.map_append]
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact List.mem_append_left _ List.mem_cons_self
    | succ i =>
      rw [show t+i.succ = t+1+i by omega]
      exact List.mem_append_right _ (ih hit _)

theorem winners {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (finish : DenseWorkers.done u n = true) :
    ∃ wins : Finset Nat, wins.card = 36 ∧
      (∀ i, i ∈ wins ↔ IsWinner js os i) ∧
      wins ⊆ ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset := by
  classical
  have pick (i : Fin js.length) : ∃! m, Occurs os i.val js[i.val] m :=
    once plan ok finish (List.getElem?_eq_getElem i.isLt)
  let chosen := fun i => Classical.choose (pick i)
  have selected (i : Fin js.length) := Classical.choose_spec (pick i)
  have inj : Function.Injective chosen := by
    intro i j eq
    obtain ⟨p,hp,_⟩ := (selected i).1
    obtain ⟨q,hq,_⟩ := (selected j).1
    change os[chosen i]? = _ at hp
    rw [eq] at hp
    have same := Option.some.inj (hp.symm.trans hq)
    exact Fin.ext (Op.probe.inj (Observation.work.inj same)).1
  let wins := Finset.univ.image chosen
  have iff' (i : Nat) : i ∈ wins ↔ IsWinner js os i := by
    constructor
    · intro hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨k.val,js[k.val],List.getElem?_eq_getElem k.isLt,(selected k).1⟩
    · rintro ⟨k,j,h,occ⟩
      obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
      subst j
      exact Finset.mem_image.mpr ⟨⟨k,lt⟩,Finset.mem_univ _,((selected ⟨k,lt⟩).2 _ occ).symm⟩
  refine ⟨wins,?_,iff',?_⟩
  · unfold wins
    rw [Finset.card_image_of_injective _ inj,
      Finset.card_univ,Fintype.card_fin,(DenseWorkers.inputs_index plan).2.2.2.1]
  · intro i hi
    obtain ⟨_,_,_,p,h,_⟩ := (iff' i).mp hi
    exact List.mem_toFinset.mpr (by simpa only [Nat.zero_add] using ticket h 0)

/-- Discarded includes every parallel success other than the designated
winner. Nonces shared across different launches remain separate issues. -/
theorem discarded {f : DenseWhir.State} {st ev : List NC4.Sparse.Byte} {n : Nat}
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : os.foldlM DenseWorkers.advance ({rest := js} : State) = some u)
    (finish : DenseWorkers.done u n = true) :
    let issues := ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset
    36 ≤ u.issued ∧ u.sid = 36 ∧ issues.card = u.issued ∧
    ∃ skipped : Finset Nat, skipped.card = u.issued-u.sid ∧
      ∀ i, i ∈ skipped ↔ i ∈ issues ∧ ¬ IsWinner js os i := by
  obtain ⟨wins,count,exact',sub⟩ := winners plan ok finish
  let issues := ((DenseWorkers.tickets 0 os).map Prod.fst).toFinset
  have size : issues.card = u.issued := by
    have h : u.issued = (DenseWorkers.tickets 0 os).length :=
      (DenseWorkers.run ok).issued.trans (Nat.zero_add _)
    rw [h]
    exact (List.toFinset_card_of_nodup (DenseWorkers.tickets_distinct 0 os).1).trans (List.length_map _)
  have le := Finset.card_le_card sub
  rw [count,size] at le
  have sid := (DenseWorkers.closed finish).2.2.1
  refine ⟨le,sid,size,issues \ wins,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset sub,size,count,sid]
  · intro i
    rw [Finset.mem_sdiff,exact']

#print axioms launch
#print axioms keep
#print axioms closing
#print axioms tracks_step
#print axioms tracks_run
#print axioms passing
#print axioms originates
#print axioms once
#print axioms digest_step
#print axioms digest_order
#print axioms limbs
#print axioms same_answer
#print axioms all_winners
#print axioms ticket
#print axioms winners
#print axioms discarded
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseWinners
