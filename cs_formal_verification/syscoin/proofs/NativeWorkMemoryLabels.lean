import NativeWorkMemoryAttachment
import NativeWorkReleaseIndependent

/-!
FF09, 21f997416a86b16836d2d0e4998cd578b6904060.

The start lock records the owner reference for each launch. There is no field for a proposed
label in the journal input. Count all starts (including WHIR), then align
the memory issue subsequences BEFORE restricting to the standard book.
An issue is the Probe record patched at completion, never the Complete
ticket. The independent journal must present probes in issue order.

Other kinds of reads remain outside this projection. In particular
an independent verification need not have an originating start in this
capture. The remainder below is counted on positions, including such
reads, without a weight or a discount for a repeated key.
-/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24576

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryLabels

open Blocks.Concrete
open CPU.Bridge.Sequence
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte)
open RetainedEpilogue.Unified
open MemoryAttachment (Item Record Labelled Stamp)
open CommitmentBook (Scope Roles Boundary)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space
  NativeSampler.limit Fintype.card

variable {W S Z D C : Type}
  {scope : Scope} {t : Observed.Capture} {os : Roles} {es : List Item} {e : Item}
  {rs : List Record} {xs : List Labelled}

/-! Standard Unified (128) and BLAKE2s with compression (1991).
Use the original request, insertion and column occurrence coordinates.
In particular the issue number in F09D is not a start ID. -/

abbrev Jobs := List CPU.Matches.Event
abbrev Slot := Nat × ProbePacket.Packet

def owned (items : List Item) (i : Nat) : Bool :=
  items.any fun y => y.use.anchor.start == i

def label (items : List Item) (a : Slot) : Option Nat :=
  if owned items a.1 then some a.1 else none

theorem owned_iff (items : List Item) (i : Nat) :
    owned items i = true ↔ ∃ y ∈ items, y.use.anchor.start = i := by
  simp only [owned,List.any_eq_true,beq_iff_eq]

theorem unique (book : CommitmentBook.build scope t os = some es)
    {x y : Item} (hx : x ∈ es) (hy : y ∈ es)
    (eq : x.use.anchor.start = y.use.anchor.start) : x = y := by
  have a := (CommitmentBook.scheduled book).2.2 x hx
  rw [eq] at a
  exact Option.some.inj (a.symm.trans ((CommitmentBook.scheduled book).2.2 y hy))

variable {upper issued : Nat} {ps : List ChunkEvidence.Packet} {raw : List Words}
  {bs : List Boundary} {ids : List (Option Nat)} {i owner : Nat}

theorem owner_iff (reg : CommitmentBook.Registration.attach upper t bs ids = some os)
    (book : CommitmentBook.build scope t os = some es) (j : Nat) :
    owned es j = true ↔ ∃ k, ids[j]? = some (some k) := by
  rw [owned_iff]
  have h := (CommitmentBook.Registration.bridge reg).2.1
  constructor
  · rintro ⟨x,hx,eq⟩
    have res := (CommitmentBook.scheduled book).2.2 x hx
    rw [eq] at res
    obtain ⟨b,_,_,_,atB,_⟩ := CommitmentBook.ingredients res
    refine ⟨b.owner,?_⟩
    unfold CommitmentBook.ownersOK at h
    rw [beq_iff_eq.mp h,List.getElem?_map]
    cases pos : os[j]? with
    | none => rw [pos] at atB; contradiction
    | some v =>
      rw [pos,Option.join_some] at atB
      rw [atB]
      rfl
  · rintro ⟨k,hk⟩
    obtain ⟨x,hx,eq,_⟩ := (CommitmentBook.owner_start book h hk).1
    exact ⟨x,hx,eq⟩

/-- Recover BOTH original request rows for this very entry. The equalities
on the chunk projections point into the original, unsorted packet stream. -/
theorem pair_rows
    (done : CommitmentBook.Deliveries.checked upper issued ps raw = some scope)
    (reg : CommitmentBook.Registration.attach upper t bs ids = some os)
    (book : CommitmentBook.build scope t os = some es)
    (he : e ∈ es) (tag : ids[e.use.anchor.start]? = some (some owner)) (u : Bool) :
    ∃ r : CommitmentBook.Deliveries.Row,
      raw[r.issue]? = some (CommitmentBook.Deliveries.encode r) ∧
      CommitmentBook.Deliveries.decode (CommitmentBook.Deliveries.encode r) = some r ∧
      r.insertion < issued ∧ r.receipt.owner = owner ∧
      r.receipt.plan.unified = u ∧ r.receipt.plan.sequence = 0 ∧
      scope.jobs[r.receipt.id.toNat]? = some r.receipt ∧
      e.use.anchor.pair.which u = r.receipt.id ∧
      r.receipt.plan = ChunkEvidence.standardPlan e.use.anchor.pair u ∧
      let a := ChunkEvidence.piece e.job u
      ChunkEvidence.project r.receipt.id ps = r.receipt.plan.encode a ∧
      a.tape.check u = true ∧ r.receipt.flat = a.cap := by
  obtain ⟨load,_⟩ := CommitmentBook.Deliveries.owner_bound done
  obtain ⟨_,_,assembly,_⟩ := CommitmentBook.Deliveries.loaded load
  obtain ⟨audit,_,packets,_⟩ := CommitmentBook.Deliveries.assembled assembly
  obtain ⟨_,b,_,bk,atB,_⟩ :=
    (CommitmentBook.Registration.bridge reg).2.2.2 _ _ tag
  obtain ⟨c,p,_,_,atC,pick,_⟩ :=
    CommitmentBook.ingredients ((CommitmentBook.scheduled book).2.2 e he)
  rw [atB,Option.join_some] at atC
  cases Option.some.inj atC
  obtain ⟨m,own,kind,_,seq,_⟩ := CommitmentBook.routing pick u
  have idEq := own.trans bk
  obtain ⟨r,pos,dec,eq,bound,_⟩ := CommitmentBook.Deliveries.at_delivery load m
  obtain ⟨_,_,_,_,y,hy,start,which,plan,_,data⟩ :=
    CommitmentBook.Registration.delivery reg book tag m idEq
  have same := unique book hy he start
  subst y
  refine ⟨r,pos,dec,bound,?_⟩
  rw [eq]
  refine ⟨idEq,kind,seq,(CommitmentBook.index audit m).2,?_⟩
  rw [kind] at which plan data
  rw [packets] at data
  exact ⟨which,plan,data.1,data.2.1,data.2.2.2⟩

/-! The role discriminator is read by absolute index. The count of two
is required only on a booked probe. A different memory job still consumes
a position. Neither the event's winner nor the verification depth selects
a probe. No event is needed for a trailing start that issued nothing. -/

def components (jobs : Jobs) (j : Nat) : Option Nat :=
  match jobs[j]? with
  | some (.memory n _) => some n
  | _ => none

def legal (jobs : Jobs) (items : List Item) : Observed.Observation → Bool
  | .work (.probe j _) =>
    decide (j < jobs.length) &&
      (!owned items j || decide (components jobs j = some 2))
  | _ => true

def issue (jobs : Jobs) : Observed.Observation → Option Slot
  | .work (.probe j p) =>
    if (components jobs j).isSome then some (j,p) else none
  | _ => none

def slots (jobs : Jobs) (obs : List Observed.Observation) : List Slot :=
  obs.filterMap (issue jobs)

def mark (items : List Item) (a : Slot) : Option Stamp :=
  if owned items a.1 then some (a.1,a.2.lo,a.2.hi,a.2.raw,a.2.passed) else none

theorem role {jobs : Jobs} {j : Nat} {p : ProbePacket.Packet}
    (ok : legal jobs es (.work (.probe j p)) = true) (h : owned es j = true) :
    components jobs j = some 2 := by
  simpa only [h,Bool.not_true,Bool.false_or,decide_eq_true_eq] using
    (show (!owned es j || decide (components jobs j = some 2)) = true from
      (Bool.and_eq_true_iff.mp ok).2)

theorem projection {jobs : Jobs} {obs : List Observed.Observation}
    (ok : obs.all (legal jobs es) = true) :
    (slots jobs obs).filterMap (mark es) = MemoryAttachment.recorded es obs := by
  rw [slots,List.filterMap_filterMap,MemoryAttachment.recorded]
  apply List.filterMap_congr
  intro o h
  have good := List.all_eq_true.mp ok o h
  cases o with
  | start | event | digest => rfl
  | work op =>
    cases op with
    | poll | publish | complete => rfl
    | probe j p =>
      change (issue jobs (.work (.probe j p))).bind (mark es) =
        if owned es j then some (j,p.lo,p.hi,p.raw,p.passed) else none
      cases own : owned es j with
      | true =>
        rw [issue,role good own]
        simp only [Option.isSome_some,↓reduceIte,Option.bind_some,mark,own]
      | false =>
        cases val : components jobs j <;>
          simp [issue,val,mark,own]

def probe (r : Record) : Option (Word × Bool) :=
  match r.read.reading with
  | .probe w b => if r.read.args.src.isMemory then some (w,b) else none
  | _ => none

def observed (rs₀ : List Record) : Nat :=
  (rs₀.filter fun r => (probe r).isSome).length

def memory (r : Record) : Bool := r.read.args.src.isMemory

/-- Source and seed are independent comparisons. A booked row must
match the full 400-word payload even when seeds coincide. The cursor counts every reservation
in the current reply's start chunk as well as all earlier chunks. -/
def agrees (cap : Observed.Capture) (items : List Item) (cursor : Nat)
    (a : Slot) (r : Record) : Bool :=
  decide (a.1 < cursor ∧
    cap.starts[a.1]?.map (fun z => (z.seed,z.bits)) =
      some (List.ofFn r.read.args.seed,r.read.args.bits) ∧
    r.read.args.lo = a.2.lo ∧ r.read.args.hi = a.2.hi ∧
    r.read.args.nonce.toNat = a.2.value ∧ probe r = some (a.2.raw,a.2.passed)) &&
    (MemoryAttachment.rowOK items (label items a,r) &&
      ReadCheck.request r.read.key r.read.args.request)

theorem agrees_iff {m : Nat} {a : Slot} {r : Record} :
    agrees t es m a r = true ↔
      (a.1 < m ∧ t.starts[a.1]?.map (fun z => (z.seed,z.bits)) =
        some (List.ofFn r.read.args.seed,r.read.args.bits) ∧
      r.read.args.lo = a.2.lo ∧ r.read.args.hi = a.2.hi ∧
      r.read.args.nonce.toNat = a.2.value ∧
      probe r = some (a.2.raw,a.2.passed)) ∧
      MemoryAttachment.rowOK es (label es a,r) = true ∧
      r.read.key = r.read.args.request := by
  rw [agrees,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true,ReadCheck.request_iff]

theorem read_probe {r : Record} {w : Word} {b : Bool}
    (h : probe r = some (w,b)) :
    memory r = true ∧ r.read.reading = .probe w b := by
  unfold probe at h
  split at h
  · rename_i v f rd
    split at h
    · rename_i yes
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨yes,rd⟩
    · contradiction
  · contradiction

/-! A tail-recursive zipper. The consumption equation has two end
conditions. It never searches ahead for an equal payload. -/

def walk (cap : Observed.Capture) (items : List Item) :
    Nat → List Record → List Slot → List Labelled → Option (List Labelled)
  | _, [], ss, acc => if ss.isEmpty then some acc.reverse else none
  | m, r :: rest, ss, acc =>
    if (probe r).isSome then
      match ss with
      | [] => none
      | a :: tail =>
        if agrees cap items (m+r.starts.length) a r then
          walk cap items (m+r.starts.length) rest tail ((label items a,r) :: acc)
        else none
    else walk cap items (m+r.starts.length) rest ss ((none,r) :: acc)

def recover (cap : Observed.Capture) (items : List Item) (log : List Record) :=
  let jobs := Chronology.events log
  if (decide (jobs.length ≤ cap.starts.length) && cap.obs.all (legal jobs items)) &&
      items.all (MemoryAttachment.probes cap) then
    walk cap items 0 log (slots jobs cap.obs) []
  else none

inductive Sync (cap : Observed.Capture) (items : List Item) :
    Nat → List Record → List Slot → List Labelled → Prop where
  | nil (m : Nat) : Sync cap items m [] [] []
  | skip {m r rest ss ys}
      (other : (probe r).isSome = false)
      (more : Sync cap items (m+r.starts.length) rest ss ys) :
      Sync cap items m (r :: rest) ss ((none,r) :: ys)
  | take {m r rest a ss ys}
      (yes : (probe r).isSome = true)
      (ok : agrees cap items (m+r.starts.length) a r = true)
      (more : Sync cap items (m+r.starts.length) rest ss ys) :
      Sync cap items m (r :: rest) (a :: ss) ((label items a,r) :: ys)

variable {m : Nat} {ss : List Slot}

theorem walked {acc : List Labelled} (ok : walk t es m rs ss acc = some xs) :
    ∃ ys, xs = acc.reverse ++ ys ∧ Sync t es m rs ss ys := by
  induction rs generalizing m ss acc with
  | nil =>
    rw [walk] at ok
    split at ok
    · rename_i empty
      have eq := List.isEmpty_iff.mp empty
      subst ss
      exact ⟨[],by rw [List.append_nil]; exact (Option.some.inj ok).symm,.nil m⟩
    · contradiction
  | cons r rest ih =>
    rw [walk.eq_def] at ok
    cases p : (probe r).isSome with
    | false =>
      simp only [p,Bool.false_eq_true,↓reduceIte] at ok
      obtain ⟨ys,eq,h⟩ := ih ok
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at eq
      exact ⟨_,eq,.skip p h⟩
    | true =>
      simp only [p,↓reduceIte] at ok
      cases ss with
      | nil => contradiction
      | cons a tail =>
        change (if agrees t es (m+r.starts.length) a r then
          walk t es (m+r.starts.length) rest tail ((label es a,r) :: acc)
          else none) = some xs at ok
        split at ok
        · rename_i test
          obtain ⟨ys,eq,h⟩ := ih ok
          rw [List.reverse_cons,List.append_assoc,List.singleton_append] at eq
          exact ⟨_,eq,.take p test h⟩
        · contradiction

theorem recovered (ok : recover t es rs = some xs) :
    (Chronology.events rs).length ≤ t.starts.length ∧
    t.obs.all (legal (Chronology.events rs) es) = true ∧
    es.all (MemoryAttachment.probes t) = true ∧
    Sync t es 0 rs (slots (Chronology.events rs) t.obs) xs := by
  unfold recover at ok
  dsimp only at ok
  split at ok
  · rename_i head
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at head
    obtain ⟨⟨bound,legalObs⟩,checks⟩ := head
    obtain ⟨ys,eq,sync⟩ := walked ok
    change xs = ys at eq
    subst ys
    exact ⟨bound,legalObs,checks,sync⟩
  · contradiction

theorem erased (h : Sync t es m rs ss xs) : MemoryAttachment.journal xs = rs := by
  unfold MemoryAttachment.journal
  induction h with
  | nil => rfl
  | skip _ _ ih => rw [List.map_cons,ih]
  | take _ _ _ ih => rw [List.map_cons,ih]

theorem one_stamp {a : Slot} {r : Record} (ok : agrees t es m a r = true) :
    MemoryAttachment.stamp (label es a,r) = (mark es a).map (fun w => (w,r)) := by
  obtain ⟨⟨_,_,lo,hi,_,p⟩,_⟩ := agrees_iff.mp ok
  have eq := (read_probe p).2
  cases own : owned es a.1 <;>
    simp [MemoryAttachment.stamp,label,mark,own,eq,lo,hi]

theorem synced (h : Sync t es m rs ss xs) :
    xs.all (MemoryAttachment.rowOK es) = true ∧
    MemoryAttachment.submitted xs = ss.filterMap (mark es) := by
  unfold MemoryAttachment.submitted
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @skip m r rest ss ys _ _ ih =>
    have empty : MemoryAttachment.stamp (none,r) = none := by
      cases r with
      | mk rd _ =>
        cases rd with
        | mk _ _ reading _ => cases reading <;> rfl
    rw [List.all_cons,Bool.and_eq_true,List.filterMap_cons,empty]
    exact ⟨⟨rfl,ih.1⟩,ih.2⟩
  | @take m r rest a ss ys _ ok _ ih =>
    rw [List.all_cons,Bool.and_eq_true]
    refine ⟨⟨(agrees_iff.mp ok).2.1,ih.1⟩,?_⟩
    rw [List.filterMap_cons,one_stamp ok,List.filterMap_cons]
    cases mark es a with
    | none => exact ih.2
    | some w =>
      change (w,r).1 :: (ys.filterMap MemoryAttachment.stamp).map Prod.fst =
        w :: ss.filterMap (mark es)
      rw [ih.2]

/-- This discharges the old labelled-input test. In particular nobody
supplies the submitted stamps or a proposed equality of the two lists. -/
theorem checked (ok : recover t es rs = some xs) :
    MemoryAttachment.journal xs = rs ∧ MemoryAttachment.check t es xs = true := by
  obtain ⟨_,legalObs,valid,seq⟩ := recovered ok
  obtain ⟨rows,order⟩ := synced seq
  rw [MemoryAttachment.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨erased seq,⟨valid,rows⟩,order.trans (projection legalObs)⟩

/-! Two directions of the occurrence rule. The absolute journal index is
pre.length. Its probe index counts only memory probes. Its reservation
cursor counts every start through this record. -/

def cursor (n : Nat) (pre : List Record) (r : Record) : Nat :=
  n + (Chronology.events pre).length + r.starts.length

theorem cursor_cons (n : Nat) (x : Record) (pre : List Record) (r : Record) :
    cursor n (x :: pre) r = cursor (n+x.starts.length) pre r := by
  rw [cursor,cursor,Chronology.events,Chronology.events,List.flatMap_cons,List.length_append]
  omega

theorem observed_cons (r : Record) (pre : List Record) :
    observed (r :: pre) =
      if (probe r).isSome then observed pre + 1 else observed pre := by
  unfold observed
  by_cases yes : (probe r).isSome = true <;> simp [yes]

theorem from_record {pre post : List Record} {r : Record}
    (h : Sync t es m (pre ++ r :: post) ss xs) (yes : (probe r).isSome = true) :
    ∃ a : Slot, ss[observed pre]? = some a ∧
      xs[pre.length]? = some (label es a,r) ∧
      agrees t es (cursor m pre r) a r = true := by
  induction pre generalizing m ss xs with
  | nil =>
    rw [List.nil_append] at h
    cases h with
    | skip no _ => rw [yes] at no; contradiction
    | take _ ok _ => exact ⟨_,rfl,rfl,ok⟩
  | cons q pre ih =>
    rw [List.cons_append] at h
    cases h with
    | skip no tail =>
      rw [observed_cons,no,List.length_cons,List.getElem?_cons_succ,cursor_cons]
      exact ih tail
    | take hit _ tail =>
      rw [observed_cons,ite_eq_left hit,List.length_cons,List.getElem?_cons_succ,
        List.getElem?_cons_succ,cursor_cons]
      exact ih tail

theorem from_slot (h : Sync t es m rs ss xs) {k : Nat} {a : Slot}
    (atK : ss[k]? = some a) :
    ∃ pre r post, rs = pre ++ r :: post ∧ observed pre = k ∧
      xs[pre.length]? = some (label es a,r) ∧
      agrees t es (cursor m pre r) a r = true := by
  induction h generalizing k with
  | nil => simp at atK
  | @skip m q rest ss ys no _ ih =>
    obtain ⟨pre,r,post,log,idx,pos,ok⟩ := ih atK
    refine ⟨q :: pre,r,post,by rw [List.cons_append,log],?_,pos,?_⟩
    · rw [observed_cons,no]; exact idx
    · rw [cursor_cons]; exact ok
  | @take m q rest b ss ys hit ok _ ih =>
    cases k with
    | zero =>
      have eq : b = a := Option.some.inj atK
      subst b
      exact ⟨[],q,rest,rfl,rfl,rfl,ok⟩
    | succ k =>
      rw [List.getElem?_cons_succ] at atK
      obtain ⟨pre,r,post,log,idx,pos,test⟩ := ih atK
      refine ⟨q :: pre,r,post,by rw [List.cons_append,log],?_,pos,?_⟩
      · rw [observed_cons,ite_eq_left hit,idx]
      · rw [cursor_cons]; exact test

theorem classified {j : Nat} {jobs : Jobs} (h : components jobs j = some 2) :
    ∃ n, jobs[j]? = some (.memory 2 n) := by
  unfold components at h
  split at h
  · rename_i n u pos
    cases Option.some.inj h
    exact ⟨u,pos⟩
  · contradiction

/-- The only rule capable of emitting a tag consumed a specific packet.
Use this also for a prefix that never got as far as a full read. -/
theorem routed {x : Labelled} {j : Nat} (h : Sync t es m rs ss xs)
    (member : x ∈ xs) (idEq : x.1 = some j) :
    ∃ pkt n, (j,pkt) ∈ ss ∧ agrees t es n (j,pkt) x.2 = true := by
  induction h with
  | nil => simp at member
  | skip _ _ ih =>
    rcases List.mem_cons.mp member with eq | tail
    · rw [eq] at idEq
      contradiction
    · exact ih tail
  | @take m r rest a tail ys _ ok _ ih =>
    rcases List.mem_cons.mp member with eq | more
    · subst x
      change label es a = some j at idEq
      unfold label at idEq
      split at idEq
      · have eq := Option.some.inj idEq
        subst j
        exact ⟨a.2,_,List.mem_cons_self,ok⟩
      · contradiction
    · obtain ⟨pkt,n,mem,test⟩ := ih more
      exact ⟨pkt,n,List.mem_cons_of_mem a mem,test⟩

theorem issue_eq {jobs : Jobs} {o : Observed.Observation} {a : Slot}
    (eq : issue jobs o = some a) : o = .work (.probe a.1 a.2) := by
  cases o with
  | start | event | digest => simp [issue] at eq
  | work op =>
    cases op with
    | poll | publish | complete => simp [issue] at eq
    | probe j p =>
      rw [issue] at eq
      split at eq
      · cases Option.some.inj eq
        rfl
      · contradiction

theorem issue_mem {jobs : Jobs} {obs : List Observed.Observation}
    {j : Nat} {pkt : ProbePacket.Packet} (h : (j,pkt) ∈ slots jobs obs) :
    Observed.Observation.work (.probe j pkt) ∈ obs := by
  obtain ⟨o,mem,eq⟩ := List.mem_filterMap.mp h
  rw [issue_eq eq] at mem
  exact mem

/-- Both the nonce and the full ten-word request were checked against the
independent record. Transport the packet verification without recomputing
the source hash in the journal loop or requiring any other journal reads. -/
theorem local_test (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es)
    (he : e ∈ es) (checks : MemoryAttachment.probes t e = true)
    {r : Record} {pkt : ProbePacket.Packet}
    (mem : Observed.Observation.work (.probe e.use.anchor.start pkt) ∈ t.obs)
    (ok : agrees t es m (e.use.anchor.start,pkt) r = true) :
    MemoryAttachment.Tested (MemoryAttachment.model sel p es) e r := by
  obtain ⟨left,right,pos⟩ := List.mem_iff_append.mp mem
  have vf := (MemoryAttachment.probe_at sel p book he checks pos).1
  obtain ⟨⟨_,header,lo,hi,nonce,probeEq⟩,row,req⟩ := agrees_iff.mp ok
  change r.read.args.lo = pkt.lo at lo
  change r.read.args.hi = pkt.hi at hi
  change r.read.args.nonce.toNat = pkt.value at nonce
  obtain ⟨isMem,reading⟩ := read_probe probeEq
  have active : owned es e.use.anchor.start = true := (owned_iff ..).mpr ⟨e,he,rfl⟩
  have tag : label es (e.use.anchor.start,pkt) = some e.use.anchor.start :=
    by simp [label,active]
  rw [tag,MemoryAttachment.rowOK] at row
  obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp row).2
  obtain ⟨start,msg⟩ := of_decide_eq_true eq
  have ye := unique book hy he start
  subst y
  change r.read.args.src.message = e.use.launch.src.message at msg
  have src : r.read.args.src.seed = e.use.launch.src.seed := congrArg Blake.hashes.hash msg
  obtain ⟨b,pair,z,_,_,_,atZ,_,good,_,defn⟩ :=
    CommitmentBook.ingredients ((CommitmentBook.scheduled book).2.2 e he)
  rw [CommitmentBook.request,decide_eq_true_eq] at good
  have hdr : z.seed = List.ofFn e.use.launch.seed ∧ z.bits = e.use.launch.bits := by
    rw [defn]
    exact ⟨good.1,good.2.1⟩
  change t.starts[e.use.anchor.start]?.map (fun q => (q.seed,q.bits)) =
    some (List.ofFn r.read.args.seed,r.read.args.bits) at header
  simp only [atZ,Option.map_some,hdr.1,hdr.2,Option.some.injEq,Prod.mk.injEq,
    List.ofFn_inj] at header
  have mode : r.read.args.src.slot = e.use.launch.src.slot ∧
      r.read.args.src.width = e.use.launch.src.width := by
    have booked := (MemoryAttachment.recovered book he).2.2.1
    change r.read.args.src.isMemory = true at isMem
    cases leftSrc : r.read.args.src with
    | lookup => rw [leftSrc,HashRead.Source.isMemory] at isMem; contradiction
    | memory =>
      cases rightSrc : e.use.launch.src with
      | lookup => rw [rightSrc,HashRead.Source.slot] at booked; contradiction
      | memory => exact ⟨rfl,rfl⟩
  have launch := (MemoryAttachment.probes_checked checks).2.launch
  have valid : r.read.args.Valid := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [← header.1,src,launch.seed]
    · rw [lo,nonce]
      exact vf.args.low
    · rw [hi,nonce]
      exact vf.args.high
    · rw [← header.2,mode.2,launch.width]
  have root : r.read.args.root = (pkt.args e.use.launch).root := by
    unfold HashRead.Args.root
    apply congrArg Blake.hashes.hash
    change List.ofFn r.read.args.seed ++ [r.read.args.lo,r.read.args.hi] =
      List.ofFn e.use.launch.seed ++ [pkt.lo,pkt.hi]
    rw [← header.1,lo,hi]
  refine MemoryAttachment.tested sel p book he r ?_ msg
  refine ⟨valid,?_,req,?_⟩
  · rw [reading,HashRead.Reading.Checked,root,← header.2]
    exact vf.probe
  · have att := MemoryAttachment.at_key sel p book he
      (Statement.packedNonce r.read.args.lo r.read.args.hi)
    rw [req,(HashRead.encoding valid).1,src,← MemoryAttachment.key_limbs e,
      att.action,mode.1,(MemoryAttachment.recovered book he).2.2.1]
    exact (NativeMemoryTrials.charge _).1

/-- In the installed model the read obligation is now local to the checked
issue. Reservation compatibility is still needed for the original caller. -/
theorem prefix_cover (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es) (ok : recover t es rs = some xs) :
    MemoryAttachment.Covers (MemoryAttachment.model sel p es) es xs := by
  intro k x atX mem inside
  obtain ⟨_,_,checks,sync⟩ := recovered ok
  cases tag : x.1 with
  | none => exact (inside ((MemoryAttachment.outside_iff atX).mpr ⟨tag,mem⟩)).elim
  | some j =>
    obtain ⟨pkt,n,slot,test⟩ := routed sync (List.mem_of_getElem? atX) tag
    have row := List.all_eq_true.mp (synced sync).1 x (List.mem_of_getElem? atX)
    rw [MemoryAttachment.rowOK,tag] at row
    obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp row).2
    have st : y.use.anchor.start = j := (of_decide_eq_true eq).1
    subst j
    exact ⟨y,hy,rfl,local_test sel p book hy (List.all_eq_true.mp checks y hy)
      (issue_mem slot) test⟩

theorem already_started {pre post : List Record} {r : Record} {j : Nat}
    (splitAt : rs = pre ++ r :: post) (lt : j < cursor 0 pre r)
    (two : components (Chronology.events rs) j = some 2) :
    ∃ n, (Chronology.events pre ++ r.starts)[j]? = some (.memory 2 n) := by
  obtain ⟨n,job⟩ := classified two
  have bound : j < (Chronology.events pre ++ r.starts).length := by
    rw [List.length_append]
    rw [cursor,Nat.zero_add] at lt
    exact lt
  have eq : Chronology.events rs =
      (Chronology.events pre ++ r.starts) ++ Chronology.events post := by
    rw [splitAt]
    unfold Chronology.events
    rw [List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rw [eq,List.getElem?_append_left bound] at job
  exact ⟨n,job⟩

def Located (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (es : List Item) (rs : List Record) (xs : List Labelled) (e : Item)
    (left : List Observed.Observation) (pkt : ProbePacket.Packet) : Prop :=
    let j := e.use.anchor.start
    let jobs := Chronology.events rs
    let s := MemoryAttachment.model sel p es
    (∃ n, jobs[j]? = some (.memory 2 n)) ∧
    ProbePacket.Verified e.use.launch pkt.index
      (ProbePacket.ordinal pkt.index (MemoryAttachment.issued j left)) pkt ∧
    ∃ pre r post, rs = pre ++ r :: post ∧
      observed pre = (slots jobs left).length ∧
      j < cursor 0 pre r ∧
      (∃ n, (Chronology.events pre ++ r.starts)[j]? = some (.memory 2 n)) ∧
      rs[pre.length]? = some r ∧ xs[pre.length]? = some (some j,r) ∧
      pre.length ∉ MemoryAttachment.outside xs ∧
      r.read.args.lo = pkt.lo ∧ r.read.args.hi = pkt.hi ∧
      r.read.args.nonce.toNat = pkt.value ∧ r.read.reading = .probe pkt.raw pkt.passed ∧
      MemoryAttachment.Tested s e r ∧
      MemoryAttachment.Attached s e r.read.key pkt.value

/-- The right issued slot even if two entries use identical source words.
The covered conclusion is for the original journal occurrence, with its
original discard flag. There is no success or completion condition. -/
theorem at_issue (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (book : CommitmentBook.build scope t os = some es)
    (he : e ∈ es)
    (ok : recover t es rs = some xs)
    {left right : List Observed.Observation} {pkt : ProbePacket.Packet}
    (pos : t.obs = left ++ .work (.probe e.use.anchor.start pkt) :: right) :
    Located sel p es rs xs e left pkt := by
  unfold Located
  intro j jobs s
  obtain ⟨_,legalObs,checks,sync⟩ := recovered ok
  have yes : owned es j = true := (owned_iff ..).mpr ⟨e,he,rfl⟩
  have mem : Observed.Observation.work (.probe j pkt) ∈ t.obs := by
    rw [pos]
    exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  have two : components jobs j = some 2 := role (List.all_eq_true.mp legalObs _ mem) yes
  have loc : (slots jobs t.obs)[(slots jobs left).length]? = some (j,pkt) := by
    have splitAt : slots jobs t.obs = slots jobs left ++ (j,pkt) :: slots jobs right := by
      rw [pos]
      change slots jobs (left ++ .work (.probe j pkt) :: right) = _
      simp [slots,List.filterMap_append,issue,two]
    rw [splitAt,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  obtain ⟨pre,r,post,splitAt,num,atR,agree⟩ := from_slot sync loc
  have tag : label es (j,pkt) = some j := by simp [label,yes]
  rw [tag] at atR
  obtain ⟨⟨before,_,lo,hi,nonce,rd⟩,_⟩ := agrees_iff.mp agree
  obtain ⟨isMem,reading⟩ := read_probe rd
  have inside : pre.length ∉ MemoryAttachment.outside xs := by
    intro bad
    have impossible : some j = none := ((MemoryAttachment.outside_iff atR).mp bad).1
    contradiction
  obtain ⟨y,hy,idEq,tested⟩ := prefix_cover sel p book ok _ _ atR isMem inside
  have eq := unique book he hy (Option.some.inj idEq)
  subst y
  have test : MemoryAttachment.Tested s e r := tested
  have att := test.attached
  change r.read.args.lo = pkt.lo at lo
  change r.read.args.hi = pkt.hi at hi
  rw [lo,hi] at att
  have actual : rs[pre.length]? = some r := by
    rw [splitAt,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  exact ⟨classified two,
    (MemoryAttachment.probe_at sel p book he (List.all_eq_true.mp checks e he) pos).1,
    pre,r,post,splitAt,num,before,already_started splitAt before two,
    actual,atR,inside,lo,hi,nonce,reading,test,att⟩

/-! Count the holes without indexing the journal repeatedly. The denotational outside list
uses indexed lookups. Its length can instead be recovered from worker
counters and the unmodified journal, with no occurrence deduplication. -/

def lost : Option Labelled → Bool
  | some (none,r) => r.read.args.src.isMemory
  | _ => false

theorem outside_count (ys : List Labelled) :
    (MemoryAttachment.outside ys).length = ys.countP (fun x => lost (some x)) := by
  change ((List.range ys.length).filter (fun k => lost ys[k]?)).length = _
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have tail :
        (((List.range ys.length).map Nat.succ).filter
          (fun k => lost (y :: ys)[k]?)).length = ys.countP (fun x => lost (some x)) := by
      rw [List.filter_map,List.length_map]
      exact ih
    rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,List.getElem?_cons_zero,
      List.countP_cons]
    by_cases h : lost (some y) = true <;>
      simp only [h,Bool.false_eq_true,↓reduceIte,List.length_cons,tail,Nat.add_zero]

theorem balance (sync : Sync t es m rs ss xs) :
    xs.countP (fun x => lost (some x)) + (ss.filterMap (mark es)).length =
      rs.countP memory := by
  induction sync with
  | nil => rfl
  | @skip m r rest ss ys _ _ ih =>
    rw [List.countP_cons,List.countP_cons]
    have eq : lost (some (none,r)) = memory r := rfl
    rw [eq]
    omega
  | @take m r rest a ss ys _ ok _ ih =>
    have yes := (read_probe (agrees_iff.mp ok).1.2.2.2.2.2).1
    change r.read.args.src.isMemory = true at yes
    cases own : owned es a.1 <;>
      simp only [List.countP_cons,List.filterMap_cons,label,mark,own,Bool.false_eq_true,
        ↓reduceIte,lost,memory,yes,List.length_cons] at ih ⊢ <;> omega

def workerTotal (cap : Observed.Capture) (x : Item) : Nat :=
  (MemoryAttachment.counts x (MemoryAttachment.issued x.use.anchor.start cap.obs)).sum

def total (cap : Observed.Capture) (items : List Item) : Nat :=
  (items.map (workerTotal cap)).sum

theorem worker_count (ok : MemoryAttachment.probes t e = true) :
    workerTotal t e = (MemoryAttachment.issued e.use.anchor.start t.obs).length := by
  have eq := (MemoryAttachment.probes_checked ok).2.order.length_eq
  rw [List.length_map,NativeWorkSchedule.length_candidates] at eq
  exact eq.symm

theorem disjoint_issue (h : owned es e.use.anchor.start = false)
    (obs : List Observed.Observation) :
    (MemoryAttachment.recorded (e :: es) obs).length =
      (MemoryAttachment.issued e.use.anchor.start obs).length +
        (MemoryAttachment.recorded es obs).length := by
  unfold owned at h
  unfold MemoryAttachment.recorded MemoryAttachment.issued
  induction obs with
  | nil => rfl
  | cons o obs ih =>
    cases o with
    | start | event | digest => exact ih
    | work op =>
      cases op with
      | poll | publish | complete => exact ih
      | probe j p =>
        by_cases eq : j = e.use.anchor.start
        · subst j
          simp only [List.filterMap_cons,List.any_cons,beq_self_eq_true,Bool.true_or,
            h,Bool.false_eq_true,↓reduceIte,List.length_cons] at ih ⊢
          omega
        · have ne : (e.use.anchor.start == j) = false := by simp [Ne.symm eq]
          cases rest : es.any (fun y => y.use.anchor.start == j) <;>
            simp only [List.filterMap_cons,List.any_cons,ne,Bool.false_or,eq,rest,
              Bool.false_eq_true,↓reduceIte,List.length_cons] at ih ⊢ <;> omega

theorem accounted
    (ordered : (es.map (fun y => y.use.anchor.start)).Pairwise (· < ·))
    (valid : es.all (MemoryAttachment.probes t) = true) :
    (MemoryAttachment.recorded es t.obs).length = total t es := by
  induction es with
  | nil =>
    have empty (obs : List Observed.Observation) :
        MemoryAttachment.recorded [] obs = [] := by
      unfold MemoryAttachment.recorded
      induction obs with
      | nil => rfl
      | cons o obs ih =>
        cases o with
        | start | event | digest => exact ih
        | work op => cases op <;> exact ih
    rw [empty]
    rfl
  | cons x rest ih =>
    rw [List.map_cons,List.pairwise_cons] at ordered
    rw [List.all_cons,Bool.and_eq_true] at valid
    have disjoint : owned rest x.use.anchor.start = false := by
      cases val : owned rest x.use.anchor.start with
      | false => rfl
      | true =>
        obtain ⟨y,hy,eq⟩ := (owned_iff ..).mp val
        have lt : x.use.anchor.start < y.use.anchor.start :=
          ordered.1 _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
        exact absurd eq.symm (Nat.ne_of_lt lt)
    rw [disjoint_issue disjoint,ih ordered.2 valid.2,← worker_count valid.1]
    simp only [total,List.map_cons,List.sum_cons]

theorem exact_count (book : CommitmentBook.build scope t os = some es)
    (ok : recover t es rs = some xs) :
    (MemoryAttachment.outside xs).length + total t es = rs.countP memory := by
  obtain ⟨_,legalObs,valid,sync⟩ := recovered ok
  have order := (CommitmentBook.scheduled book).2.1
  rw [← (CommitmentBook.scheduled book).1,List.map_map] at order
  have h := balance sync
  rw [projection legalObs,accounted order valid] at h
  rw [outside_count]
  exact h

theorem empty_iff (book : CommitmentBook.build scope t os = some es)
    (ok : recover t es rs = some xs) :
    MemoryAttachment.outside xs = [] ↔ rs.countP memory = total t es := by
  have h := exact_count book ok
  constructor
  · intro empty
    rw [empty,List.length_nil,Nat.zero_add] at h
    exact h.symm
  · intro eq
    exact List.eq_nil_of_length_eq_zero (by omega)

/-- Explicit closed-form remainder for a successful check. Every memory
verification and full read stays here, along with other memory jobs'
probes. The difference cannot underflow by exact_count. -/
def remainder (cap : Observed.Capture) (items : List Item) (log : List Record) : Nat :=
  log.countP memory - total cap items

theorem remainder_eq (book : CommitmentBook.build scope t os = some es)
    (ok : recover t es rs = some xs) :
    remainder t es rs = (MemoryAttachment.outside xs).length := by
  have eq := exact_count book ok
  unfold remainder
  omega

/-! A byte-facing entry point. F09C snapshots are independently keyed
at commitment time. F09D rows have their own request order. Only a
referenced snapshot needs a matching pair. A typed StartRow permits a
cut before either optional finalization event. -/

structure Snapshot where
  owner : Nat
  batch : ChunkEvidence.Batch
  binary : ChunkEvidence.Batch
  words : Words

def unpack (s : Snapshot) :=
  CommitmentBook.Producer.decode s.owner s.batch s.binary s.words

structure Export where
  limit : Nat
  count : Nat
  packets : List ChunkEvidence.Packet
  deliveries : List Words
  seals : List Snapshot
  owners : List (Option Nat)
  starts : List Observed.StartRow
  events : List Observed.Event
  wire : List Byte

structure Output where
  capture : Observed.Capture
  scope : Scope
  views : List CommitmentBook.Producer.View
  roles : Roles
  entries : List Item
  rows : List Labelled

def linked (d : Export) (s : Scope) (x : CommitmentBook.Producer.View) : Bool :=
  if some x.boundary.owner ∈ d.owners then CommitmentBook.Producer.link s x else true

def run (d : Export) (log : List Record) : Option Output := do
  let obs ← ObservationWire.decode d.wire
  let cap : Observed.Capture := ⟨d.starts,d.events,obs⟩
  let s ← CommitmentBook.Deliveries.checked d.limit d.count d.packets d.deliveries
  let vs ← d.seals.mapM unpack
  let tags ← CommitmentBook.Registration.attach d.limit cap
    (vs.map CommitmentBook.Producer.View.boundary) d.owners
  if vs.all (linked d s) then
    let items ← CommitmentBook.build s cap tags
    let rows ← recover cap items log
    some ⟨cap,s,vs,tags,items,rows⟩
  else none

variable {d : Export} {out : Output}

structure Decoded (x : Export) (log : List Record) (o : Output) : Prop where
  wire : ObservationWire.decode x.wire = some o.capture.obs
  starts : o.capture.starts = x.starts
  events : o.capture.events = x.events
  deliveries : CommitmentBook.Deliveries.checked x.limit x.count x.packets x.deliveries =
    some o.scope
  snapshots : x.seals.mapM unpack = some o.views
  reg : CommitmentBook.Registration.attach x.limit o.capture
    (o.views.map CommitmentBook.Producer.View.boundary) x.owners = some o.roles
  links : o.views.all (linked x o.scope) = true
  book : CommitmentBook.build o.scope o.capture o.roles = some o.entries
  labels : recover o.capture o.entries log = some o.rows

theorem decoded (ok : run d rs = some out) : Decoded d rs out := by
  unfold run at ok
  obtain ⟨obs,wire,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,done,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨vs,seals,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tags,reg,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · rename_i links
    obtain ⟨items,book,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rows,labels,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact ⟨wire,rfl,rfl,done,seals,reg,links,book,labels⟩
  · contradiction

theorem snapshot_mem {qs : List Snapshot} {vs : List CommitmentBook.Producer.View}
    {v : CommitmentBook.Producer.View} (read : qs.mapM unpack = some vs) (hv : v ∈ vs) :
    ∃ q ∈ qs, unpack q = some v := by
  induction qs generalizing vs with
  | nil =>
    simp only [List.mapM_nil] at read
    cases Option.some.inj read
    simp at hv
  | cons q qs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      pure,Option.some.injEq] at read
    obtain ⟨x,hx,ys,tail,rfl⟩ := read
    rcases List.mem_cons.mp hv with eq | more
    · subst v
      exact ⟨q,List.mem_cons_self,hx⟩
    · obtain ⟨a,m,h⟩ := ih tail more
      exact ⟨a,List.mem_cons_of_mem q m,h⟩

/-- Exact reservation and independent preimage for every selected entry.
No start, owner, snapshot, delivery position or cap is supplied as a match. -/
theorem origin (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (ok : run d rs = some out) (he : e ∈ out.entries) :
    let j := e.use.anchor.start
    ∃ q ∈ d.seals, ∃ v : CommitmentBook.Producer.View,
      unpack q = some v ∧ d.owners[j]? = some (some q.owner) ∧
      q.owner < d.limit ∧ q.words.length = 390 ∧
      e.use.launch.src.message = CommitmentBook.Producer.payload v ∧
      (∀ n, MemoryAttachment.Attached (MemoryAttachment.model sel p out.entries)
        e (MemoryAttachment.key e n) n) ∧
      e.use.anchor.ticket = CommitmentBook.ticket out.capture j ∧
      ObservationWire.At d.wire e.use.anchor.ticket (.start j) ∧
      (∃ row, d.starts[j]? = some row ∧ row.seed = CommitmentBook.Producer.digest v ∧
        row.bits = 19) ∧
      ∀ u : Bool, ∃ r : CommitmentBook.Deliveries.Row,
        d.deliveries[r.issue]? = some (CommitmentBook.Deliveries.encode r) ∧
        CommitmentBook.Deliveries.decode (CommitmentBook.Deliveries.encode r) = some r ∧
        r.insertion < d.count ∧ r.receipt.owner = q.owner ∧
        r.receipt.plan.unified = u ∧ r.receipt.plan.sequence = 0 ∧
        out.scope.jobs[r.receipt.id.toNat]? = some r.receipt ∧
        e.use.anchor.pair.which u = r.receipt.id ∧
        r.receipt.plan = ChunkEvidence.standardPlan e.use.anchor.pair u ∧
        let a := ChunkEvidence.piece e.job u
        ChunkEvidence.project r.receipt.id d.packets = r.receipt.plan.encode a ∧
        a.tape.check u = true ∧ r.receipt.flat = a.cap := by
  intro j
  have h := decoded ok
  obtain ⟨k,hk⟩ := (owner_iff h.reg h.book j).mp ((owned_iff ..).mpr ⟨e,he,rfl⟩)
  obtain ⟨bound,b,mem,bk,_,_⟩ := (CommitmentBook.Registration.bridge h.reg).2.2.2 j k hk
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp mem
  subst b
  obtain ⟨q,hq,rd⟩ := snapshot_mem h.snapshots hv
  unfold unpack at rd
  have data := CommitmentBook.Producer.decoded rd
  have same : q.owner = k := data.2.1.symm.trans bk
  have selected : some v.boundary.owner ∈ d.owners := by
    rw [bk]
    exact List.mem_of_getElem? hk
  have link := List.all_eq_true.mp h.links v hv
  rw [linked,ite_eq_left selected] at link
  have tag : d.owners[j]? = some (some q.owner) := by rw [same,hk]
  obtain ⟨y,hy,st,tk,_,msg,⟨row,atR,seed,bits,start,_⟩,_,boundKey⟩ :=
    MemoryAttachment.from_owner sel p h.deliveries rd h.reg h.book
      (List.mem_map.mpr ⟨v,hv,rfl⟩) tag link
  have ye := unique h.book hy he st
  subst y
  rw [h.starts] at atR
  refine ⟨q,hq,v,rd,tag,by rw [same]; exact bound,data.1,msg,boundKey,tk,?_,
    ⟨row,atR,seed,bits⟩,pair_rows h.deliveries h.reg h.book he tag⟩
  rw [tk]
  exact (ObservationWire.at_iff h.wire).mpr start

/-- The optional completed start codec proves the actual 52-byte slice.
The prefix checker above does not require the report fields. -/
theorem completed_start {bytes : List Byte} (ok : run d rs = some out)
    (wire : StartWire.decode bytes = some d.starts) (he : e ∈ out.entries) :
    let j := e.use.anchor.start
    ∃ r ws, d.starts[j]? = some r ∧
      NC4.Sparse.wordsOf (StartWire.slice bytes j) = some ws ∧
      StartWire.unpack j ws = some r ∧ r.seed = List.ofFn e.use.launch.seed := by
  intro j
  have h := decoded ok
  obtain ⟨b,p,r,_,_,_,row,_,req,_,eq⟩ :=
    CommitmentBook.ingredients ((CommitmentBook.scheduled h.book).2.2 e he)
  rw [h.starts] at row
  obtain ⟨ws,_,atW,back⟩ := StartWire.occurrence wire row
  rw [CommitmentBook.request,decide_eq_true_eq] at req
  refine ⟨r,ws,row,atW,back,?_⟩
  conv_rhs => rw [eq]
  exact req.1

/-- Invert an ordinal, preserving the absolute observation ticket. -/
theorem position {jobs : Jobs} {obs : List Observed.Observation}
    {a : Slot} {k : Nat} (atK : (slots jobs obs)[k]? = some a) :
    ∃ tick, obs[tick]? = some (.work (.probe a.1 a.2)) ∧
      (slots jobs (obs.take tick)).length = k := by
  unfold slots at atK ⊢
  induction obs generalizing k with
  | nil => simp at atK
  | cons o obs ih =>
    rw [List.filterMap_cons] at atK
    cases eq : issue jobs o with
    | none =>
      rw [eq] at atK
      obtain ⟨tick,found,num⟩ := ih atK
      refine ⟨tick+1,found,?_⟩
      rw [List.take_succ_cons,List.filterMap_cons,eq]
      exact num
    | some b =>
      rw [eq] at atK
      change (b :: obs.filterMap (issue jobs))[k]? = some a at atK
      cases k with
      | zero =>
        have same : b = a := Option.some.inj atK
        subst b
        exact ⟨0,congrArg some (issue_eq eq),rfl⟩
      | succ k =>
        rw [List.getElem?_cons_succ] at atK
        obtain ⟨tick,found,num⟩ := ih atK
        refine ⟨tick+1,found,?_⟩
        rw [List.take_succ_cons,List.filterMap_cons,eq]
        exact congrArg Nat.succ num

/-- From the unlabelled journal to its independently framed probe.
The label at this absolute journal position is present exactly when
the recorded reservation has an owner. -/
theorem journal_slot {pre post : List Record} {r : Record}
    (ok : run d (pre ++ r :: post) = some out)
    (yes : (probe r).isSome = true) :
    let jobs := Chronology.events (pre ++ r :: post)
    ∃ a : Slot, (slots jobs out.capture.obs)[observed pre]? = some a ∧
      out.rows[pre.length]? = some (label out.entries a,r) ∧
      agrees out.capture out.entries (cursor 0 pre r) a r = true ∧
      (∃ tick, ObservationWire.At d.wire tick (.work (.probe a.1 a.2)) ∧
        (slots jobs (out.capture.obs.take tick)).length = observed pre) ∧
      (pre.length ∉ MemoryAttachment.outside out.rows ↔
        ∃ k, d.owners[a.1]? = some (some k)) := by
  intro jobs
  have h := decoded ok
  obtain ⟨a,atA,atR,test⟩ := from_record (recovered h.labels).2.2.2 yes
  have mem := (read_probe (agrees_iff.mp test).1.2.2.2.2.2).1
  obtain ⟨tick,hit,num⟩ := position atA
  refine ⟨a,atA,atR,test,⟨tick,(ObservationWire.at_iff h.wire).mpr hit,num⟩,?_⟩
  rw [← owner_iff h.reg h.book,MemoryAttachment.outside_iff atR]
  change (¬ (label out.entries a = none ∧ memory r = true)) ↔ _
  cases flag : owned out.entries a.1 <;> simp [label,flag,mem]

/-- Verification and full draws have no issue ticket in this projection.
They are retained, without any attempt to guess a source by value. -/
theorem other_read {r : Record} {k : Nat}
    (ok : run d rs = some out) (atK : rs[k]? = some r)
    (other : probe r = none) :
    out.rows[k]? = some (none,r) ∧
      (k ∈ MemoryAttachment.outside out.rows ↔ memory r = true) := by
  have h := decoded ok
  rw [← (checked h.labels).1,MemoryAttachment.journal,List.getElem?_map] at atK
  obtain ⟨⟨tag,v⟩,pos,eq⟩ := Option.map_eq_some_iff.mp atK
  change v = r at eq
  subst v
  cases tag with
  | none =>
    refine ⟨pos,?_⟩
    rw [MemoryAttachment.outside_iff pos]
    exact ⟨fun a => a.2,fun a => ⟨rfl,a⟩⟩
  | some j =>
    obtain ⟨pkt,n,_,test⟩ := routed (recovered h.labels).2.2.2
      (List.mem_of_getElem? pos) (j := j) rfl
    have bad : probe r = some (pkt.raw,pkt.passed) := (agrees_iff.mp test).1.2.2.2.2.2
    rw [other] at bad
    contradiction

/-- Converse at an absolute observations.bin record. The right side
contains the checked worker prefix, exact journal position and actual
action, charge, geometry and factor projections from Located. The left
side is a lookup in the independent vector, including repeated IDs. -/
theorem wire_slot (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (ok : run d rs = some out)
    {ticket : Nat} {pkt : ProbePacket.Packet}
    (hit : ObservationWire.At d.wire ticket (.work (.probe i pkt))) :
    (∃ k, d.owners[i]? = some (some k)) ↔
      ∃ y ∈ out.entries, y.use.anchor.start = i ∧
        Located sel p out.entries rs out.rows y (out.capture.obs.take ticket) pkt := by
  have h := decoded ok
  rw [← owner_iff h.reg h.book,owned_iff]
  constructor
  · rintro ⟨y,hy,st⟩
    have atW := (ObservationWire.at_iff h.wire).mp hit
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atW
    have splitAt := List.take_append_drop ticket out.capture.obs
    rw [List.drop_eq_getElem_cons lt,eq,← st] at splitAt
    exact ⟨y,hy,st,at_issue sel p h.book hy h.labels splitAt.symm⟩
  · rintro ⟨y,hy,st,_⟩
    exact ⟨y,hy,st⟩

/-- Even if the single claimed attempt stops without output, its original
events determine the same job positions. The read checker needs no
assumption of policy termination. -/
theorem interrupted {quota : CPU.Quota} {used : Bool}
    {attempts : List (CPU.Reservation.Attempt D)} {a : CPU.Reservation.Attempt D}
    (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (ok : run d rs = some out)
    (fit : CommitmentBook.reserved p.book (out.entries.map CommitmentBook.Entry.job) = true)
    (events : Chronology.events rs = CPU.Reservation.observed attempts)
    (replay : CPU.Reservation.replay quota used attempts = true)
    (mem : a ∈ attempts) (claim : a.claimed = true) (no : a.output = none) :
    CPU.Reservation.returned attempts = [] ∧
      Chronology.events (MemoryAttachment.journal out.rows) = a.events ∧
      (∀ g, CPU.Bridge.trace (FixedInputs.stopped sel (MemoryAttachment.install p out.entries)) g =
        CPU.Bridge.trace (FixedInputs.stopped sel p) g) ∧
      MemoryAttachment.Covers (MemoryAttachment.model sel p out.entries) out.entries out.rows ∧
      (MemoryAttachment.outside out.rows).length + total out.capture out.entries =
        rs.countP memory := by
  have h := decoded ok
  refine ⟨(CPU.Reservation.interrupted replay mem claim no).2,?_,
    (MemoryAttachment.caller sel p fit).2.2.2,prefix_cover sel p h.book h.labels,
    exact_count h.book h.labels⟩
  rw [(checked h.labels).1,events,(CPU.Reservation.exclusive replay mem claim).2.2.1]

open V33.NativeRoute.Finalized (Provider)

theorem registered {U B : Type}
    {cmd : GuestPublication.Command U} {site : GuestPublication.Site}
    {engine : FixedExecution.Engine B Z Words} {pub : GuestPublication.Publication D}
    {pr : Provider} {guest : GuestPublication.Run} {b : FixedExecution.Bound U}
    {ticket : CPU.Reservation.Output D} {hist : ReleaseStream.History}
    {report : ReleaseStream.Report}
    (accepted : GuestPublication.validate cmd site engine rs pr pub =
      some (guest,b,ticket,hist,report))
    (ok : run d rs = some out)
    (fit : CommitmentBook.reserved engine.book (out.entries.map CommitmentBook.Entry.job) = true) :
    let sel := FixedExecution.selection b
    let p := FixedExecution.compile (FixedExecution.driver b.app engine)
    let q := MemoryAttachment.install p out.entries
    let o := GuestPublication.observe cmd site b pub
    Joined (FixedInputs.policy q) q.count [] ∧
      OuterDelivery.Front sel q rs pr o ticket hist report ∧
      OuterDelivery.copied o ∧ ¬ OuterDelivery.clash (OuterDelivery.inputAt sel q rs) report ∧
      Chronology.events rs = ticket.runs.flatMap CPU.Matches.Capture.events ∧
      MemoryAttachment.Covers (MemoryAttachment.model sel p out.entries) out.entries out.rows ∧
      (∀ g, CPU.Bridge.trace (FixedInputs.stopped sel q) g =
        CPU.Bridge.trace (FixedInputs.stopped sel p) g) ∧
      (MemoryAttachment.outside out.rows).length + total out.capture out.entries =
        rs.countP memory := by
  intro sel p q o
  have h := decoded ok
  obtain ⟨erase,pass⟩ := checked h.labels
  rw [← erase] at accepted
  obtain ⟨joined,front,copy,clearance,cover,trace,_⟩ :=
    MemoryAttachment.registered accepted h.book fit pass
  rw [erase] at front clearance
  have hit : ticket ∈ CPU.Reservation.returned o.attempts := by
    have first : (CPU.Reservation.returned o.attempts).head? = some ticket := front.first
    cases eq : CPU.Reservation.returned o.attempts with
    | nil => rw [eq] at first; contradiction
    | cons x tail =>
      rw [eq,List.head?_cons] at first
      cases Option.some.inj first
      exact List.mem_cons_self
  exact ⟨joined,front,copy,clearance,
    front.events.trans (CPU.Reservation.sole_output front.reserved hit).2.2.2.2.1,
    cover,trace,exact_count h.book h.labels⟩

/-! Completed starts can also be compared with the original report
counters and first passes. These witnesses are unnecessary at a cut. -/

def reportOK (cap : Observed.Capture) (jobs : Jobs) (x : Item) : Bool :=
  let j := x.use.anchor.start
  let ps₀ := MemoryAttachment.issued j cap.obs
  let ns := MemoryAttachment.counts x ps₀
  match cap.starts[j]?, jobs[j]? with
  | some r, some (.memory 2 n) =>
    decide (r.report.bind (fun q => cap.events[q]?) =
      some (.search r.seed r.bits ns (Observed.passing ns.length ps₀) n))
  | _, _ => false

def complete (bytes : List Byte) (o : Output) (log : List Record) : Bool :=
  decide (StartWire.eventCheck bytes o.capture.events = some o.capture.starts) &&
    o.entries.all (reportOK o.capture (Chronology.events log))

theorem reported {bytes : List Byte} (ok : run d rs = some out)
    (full : complete bytes out rs = true) (he : e ∈ out.entries) :
    let j := e.use.anchor.start
    let ps₀ := MemoryAttachment.issued j out.capture.obs
    let ns := MemoryAttachment.counts e ps₀
    ∃ r v q n, d.starts[j]? = some r ∧
      (Chronology.events rs)[j]? = some (.memory 2 n) ∧
      r.verification = some v ∧ r.report = some q ∧
      d.events[v]? = some (.verification r.seed n r.bits) ∧
      d.events[q]? = some (.search r.seed r.bits ns (Observed.passing ns.length ps₀) n) ∧
      ns.sum = ps₀.length ∧ (ps₀.map ProbePacket.Packet.value).Perm
        (NativeWorkSchedule.candidates ns) := by
  intro j ps₀ ns
  have h := decoded ok
  have probes := List.all_eq_true.mp (recovered h.labels).2.2.1 e he
  rw [complete,Bool.and_eq_true,decide_eq_true_eq] at full
  have records := (StartWire.eventCheck_iff.mp full.1).2
  have check := List.all_eq_true.mp full.2 e he
  unfold reportOK at check
  dsimp only at check
  split at check
  · rename_i r n start job
    have report := of_decide_eq_true check
    obtain ⟨v,q,w,counts,passing,vEq,qEq,verified,search⟩ :=
      records r (List.mem_of_getElem? start)
    rw [qEq,Option.bind_some,search] at report
    have win : w = n := by
      cases Option.some.inj report
      rfl
    subst w
    rw [← h.starts,← h.events]
    exact ⟨r,v,q,n,start,job,vEq,qEq,verified,search.trans report,
      worker_count probes,(MemoryAttachment.probes_checked probes).2.order⟩
  · contradiction

/-! Total accounting over the original evidence family. An absent export,
a failed parse or a rejected comparison leaves every memory position
of that journal outstanding. This does not price missing physical data. -/

def splitCount (log : List Record) (input : Option Export) : Nat × Nat :=
  match input.bind (fun x => run x log) with
  | none => (log.countP memory,0)
  | some o => (remainder o.capture o.entries log,total o.capture o.entries)

theorem split_eq (log : List Record) (input : Option Export) :
    (splitCount log input).1 + (splitCount log input).2 = log.countP memory := by
  unfold splitCount
  cases h : input.bind (fun x => run x log) with
  | none => rfl
  | some o =>
    obtain ⟨x,_,check⟩ := Option.bind_eq_some_iff.mp h
    have data := decoded check
    change remainder o.capture o.entries log + total o.capture o.entries = _
    rw [remainder_eq data.book data.labels]
    exact exact_count data.book data.labels

theorem population (cs : Finset C) (obs : C → BudgetProjection.Evidence D)
    (input : C → Option Export) :
    (∑ c ∈ cs, (splitCount (obs c).journal (input c)).1) +
    (∑ c ∈ cs, (splitCount (obs c).journal (input c)).2) =
    ∑ c ∈ cs, (obs c).journal.countP memory := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => split_eq _ _)

/-- The positional attachment changes neither the journal nor the dump
tested by ReleaseIndependent, even for a capture with no return. -/
theorem same_dump (sel : FixedInputs.Selection W) (p : FixedInputs.Program S Z Words)
    (ev : BudgetProjection.Evidence D) (ok : run d ev.journal = some out)
    (fit : CommitmentBook.reserved p.book (out.entries.map CommitmentBook.Entry.job) = true) :
    MemoryAttachment.journal out.rows = ev.journal ∧
    ReleaseIndependent.checkedDump sel (MemoryAttachment.install p out.entries) ev =
      ReleaseIndependent.checkedDump sel p ev := by
  refine ⟨(checked (decoded ok).labels).1,?_⟩
  simp only [ReleaseIndependent.checkedDump,MemoryAttachment.same_return sel p fit]

/-- A small positional control only. Equal rejected packet values, reversed
completion order, one WHIR start and an unsupported memory width. -/
theorem ordering_control :
    let z : ProbePacket.Packet := ⟨0,0,0,2678887310,false⟩
    let jobs : Jobs := [.memory 2 0,.lookup (.unified_reduced_machine,0) 0,
      .whir (.unified_reduced_machine,0),.memory 11 0,.memory 2 0]
    let stream : List Observed.Observation :=
      [.start 0,.start 1,.start 2,.start 3,.start 4,
       .work (.probe 4 z),.work (.probe 2 z),.work (.probe 3 z),
       .work (.probe 1 z),.work (.probe 0 z),.work (.complete 9),.work (.complete 8),
       .work (.complete 7),.work (.complete 6),.work (.complete 5)]
    slots jobs stream = [(4,z),(3,z),(0,z)] ∧
    legal jobs [] (.work (.probe 5 z)) = false ∧
    slots jobs (stream.take 9) = [(4,z),(3,z)] := by
  decide

#print axioms Jobs
#print axioms Slot
#print axioms owned
#print axioms label
#print axioms owned_iff
#print axioms unique
#print axioms owner_iff
#print axioms pair_rows
#print axioms components
#print axioms legal
#print axioms issue
#print axioms slots
#print axioms mark
#print axioms role
#print axioms projection
#print axioms probe
#print axioms observed
#print axioms memory
#print axioms agrees
#print axioms agrees_iff
#print axioms read_probe
#print axioms walk
#print axioms recover
#print axioms Sync
#print axioms walked
#print axioms recovered
#print axioms erased
#print axioms one_stamp
#print axioms synced
#print axioms checked
#print axioms cursor
#print axioms cursor_cons
#print axioms observed_cons
#print axioms from_record
#print axioms from_slot
#print axioms classified
#print axioms routed
#print axioms issue_eq
#print axioms issue_mem
#print axioms local_test
#print axioms prefix_cover
#print axioms already_started
#print axioms Located
#print axioms at_issue
#print axioms lost
#print axioms outside_count
#print axioms balance
#print axioms workerTotal
#print axioms total
#print axioms worker_count
#print axioms disjoint_issue
#print axioms accounted
#print axioms exact_count
#print axioms empty_iff
#print axioms remainder
#print axioms remainder_eq
#print axioms Snapshot
#print axioms unpack
#print axioms Export
#print axioms Output
#print axioms linked
#print axioms run
#print axioms Decoded
#print axioms decoded
#print axioms snapshot_mem
#print axioms origin
#print axioms completed_start
#print axioms position
#print axioms journal_slot
#print axioms other_read
#print axioms wire_slot
#print axioms interrupted
#print axioms registered
#print axioms reportOK
#print axioms complete
#print axioms reported
#print axioms splitCount
#print axioms split_eq
#print axioms population
#print axioms same_dump
#print axioms ordering_control

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.MemoryLabels
