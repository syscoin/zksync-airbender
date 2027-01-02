import NativeWorkRecordedRun
import NativeWorkProbePacket

/-! Connect checked packets to actual native reads of the recorded caller.
A supplied key binding is independent of the observed worker schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.RecordedRun
open Events Blocks.Concrete Blocks.WorkView ProbePacket
variable {J K : Type} (c : Config J) {base : Scenario J K}
  {l : ProbePacket.Launch} {width : Nat} {ns : List Nat} {ps : List Packet}

def packetInput (p : Packet) := Input.issue p.index p.value p.raw.toNat

def onlyIssues (xs : List Input) :=
  xs.filter (fun a => match a with | .issue .. => true | _ => false)

theorem probe (binding : Binding c base width)
    (slot : c.header.slot = l.src.slot)
    (seed : c.seed = RetainedEpilogue.Unified.Statement.digest l.src.seed)
    {p : Packet} {w i : Nat} (checked : Verified l w i p) :
    NativeRead (base.req (c.header.key p.value)) (mode base (c.header.key p.value))
      .probe (.word p.raw.toNat) := by
  obtain ⟨a,b,d⟩ := binding.candidate p.value checked.below_limit
  apply HashRead.read_at_key (checked.toMatches base (c.header.key p.value) false ?_ ?_)
  · exact Prod.ext (b.trans seed) (Fin.ext d)
  · unfold Header.bound at a
    rw [← slot]
    cases e : c.header.slot with
    | lookup k => rw [e] at a; exact a
    | memory => rw [e] at a; rw [a.1]; rfl

def Genuine (base : Scenario J K) (xs : List Input) :=
  ∀ w n v, Input.issue w n v ∈ xs →
    NativeRead (base.req (c.header.key n)) (mode base (c.header.key n))
      .probe (.word v)

theorem genuine (binding : Binding c base width)
    (slot : c.header.slot = l.src.slot)
    (seed : c.seed = RetainedEpilogue.Unified.Statement.digest l.src.seed)
    (checked : ProbePacket.Checked l ns ps) {xs : List Input}
    (order : onlyIssues xs = ps.map packetInput) :
    Genuine c base xs := by
  intro w n v mem
  have found : Input.issue w n v ∈ onlyIssues xs :=
    List.mem_filter.mpr ⟨mem,rfl⟩
  rw [order] at found
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp found
  obtain ⟨pre,post,split⟩ := List.append_of_mem hp
  have ok := (checked.packets pre p post split).1
  cases eq
  exact probe c binding slot seed ok

variable {q z : Machine} {sched : Schedule} {xs : List Input} {h : Seen J}

theorem authenticated (d : Aligned sched q.history.length xs)
    (ok : run c q.history.length q xs = some z)
    (past : boundary c sched h = some (settle c sched q))
    (before : authentic (Events.job c sched base) h)
    (correct : Genuine c base xs) :
    authentic (Events.job c sched base) (feed c h xs) := by
  induction xs generalizing q h with
  | nil => exact before
  | cons a xs ih =>
    simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨q',st,sub⟩ := ok
    have len : q'.history.length = q.history.length + 1 := by
      rw [extends_history c st,List.length_cons]
    obtain ⟨stepPast,read⟩ := advance c d.first st past
    refine ih (q := q') (by rw [len]; exact d.tail) (by rw [len]; exact sub)
      stepPast ?_ (fun w n v mem => correct w n v (List.mem_cons_of_mem _ mem))
    cases a with
    | quiet => exact before
    | issue w n v =>
      exact ⟨before,.probe,read w n v rfl,correct w n v (by simp)⟩

theorem feed_length : (feed c h xs).length = h.length + (onlyIssues xs).length := by
  induction xs generalizing h with
  | nil => simp [feed,onlyIssues]
  | cons a xs ih =>
    rw [feed,ih]
    cases a <;> simp [Input.feed,onlyIssues]
    omega

private theorem sum_bound (k : Nat) (len : ∀ i ∈ ns, i ≤ k) : ns.sum ≤ ns.length*k := by
  induction ns with
  | nil => simp
  | cons x xs ih =>
    have h := len x (by simp)
    have a := ih fun i hi => len i (by simp [hi])
    rw [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem prefix_bound (slot : c.header.slot = l.src.slot)
    (cores : c.cores = l.cores) (checked : ProbePacket.Checked l ns ps)
    (order : onlyIssues xs = ps.map packetInput) :
    (feed c [] xs).length ≤ c.size * c.cap := by
  have width : l.bits = bits c.header.slot := by
    rw [checked.launch.width,slot]
    cases l.src <;> rfl
  have serialWidth := (dispatch c.header.slot).1
  have dim : c.size = l.workers := by
    simp [Config.size,ProbePacket.Launch.workers,cores,serialWidth,width]
  have cap : c.cap = l.capacity := by
    simp [Config.cap,ProbePacket.Launch.capacity,dim,serialWidth,width]
  have len := checked.order.length_eq
  rw [List.length_map,NativeWorkSchedule.length_candidates] at len
  rw [feed_length,order,List.length_map,List.length_nil,Nat.zero_add,len,dim,cap,← checked.width]
  exact sum_bound l.capacity checked.prefix_bound

variable {winner : Nat}

theorem checked_prefix (binding : Binding c base width)
    (slot : c.header.slot = l.src.slot)
    (seed : c.seed = RetainedEpilogue.Unified.Statement.digest l.src.seed)
    (cores : c.cores = l.cores)
    (ok : accept c xs winner = true)
    (checked : ProbePacket.Checked l ns ps)
    (order : onlyIssues xs = ps.map packetInput) :
    let t := Events.job c (scheduler xs) base
    let u := feed c [] xs
    authentic t u ∧ u.length + 2 ≤ t.fuel ∧ t.next u = some (c.header.key winner,.probe) := by
  have enough := prefix_bound c slot cores checked order
  have read := (final_reads c ok 0).1
  unfold accept at ok
  split at ok
  · contradiction
  next z eq =>
    exact ⟨authenticated c (q := initial c) (h := []) (aligned xs) eq rfl trivial
      (genuine c binding slot seed checked order),
      Nat.add_le_add_right enough 2,read⟩

/-- Replaying the exact packet prefix consumes its real share of the
fixed caller's fuel. The two remaining calls can be made at the same
key without postulating that the work search fits a separate quota. -/
theorem fixed_prefix (binding : Binding c base width)
    (slot : c.header.slot = l.src.slot)
    (seed : c.seed = RetainedEpilogue.Unified.Statement.digest l.src.seed)
    (cores : c.cores = l.cores)
    (ok : accept c xs winner = true)
    {bs : List NC4.Sparse.Byte} (packetCheck : ProbePacket.audit l ns bs = true)
    (linked : ∀ ps, bs = ProbePacket.wire ps → onlyIssues xs = ps.map packetInput) :
    let t := Events.job c (scheduler xs) base
    let u := feed c [] xs
    fixed t = play t.next (atHash t.req (mode t) RetainedEpilogue.Unified.Statement.hash)
      (t.fuel - u.length) u ∧ u.length + 2 ≤ t.fuel ∧
      t.next u = some (c.header.key winner,.probe) := by
  obtain ⟨ps,wire,check⟩ := ProbePacket.audit_sound packetCheck
  obtain ⟨a,b,d⟩ := checked_prefix c binding slot seed cores ok check (linked ps wire)
  exact ⟨prefix_play _ _ a (Nat.le_trans (Nat.le_add_right _ 2) b),b,d⟩

/-- Exact registration of every issue in order, including losing work.
The same packet sequence is hashed and compared to the bytes on disk. -/
def accepts (l : ProbePacket.Launch) (ns : List Nat) (ps : List Packet)
    (bs : List NC4.Sparse.Byte) (xs : List Input) (winner : Nat) : Bool :=
  accept c xs winner && ProbePacket.audit l ns bs && decide (bs = ProbePacket.wire ps) &&
    decide (onlyIssues xs = ps.map packetInput)

theorem checked_execution (binding : Binding c base width)
    (slot : c.header.slot = l.src.slot)
    (seed : c.seed = RetainedEpilogue.Unified.Statement.digest l.src.seed)
    (cores : c.cores = l.cores)
    {bs : List NC4.Sparse.Byte} (ok : accepts c l ns ps bs xs winner = true)
    {word : Nat} (pass : c.pass word = true) {reply : Visible}
    (verify : NativeRead (base.req (c.header.key winner)) (mode base (c.header.key winner))
      .probe (.word word))
    (full : NativeRead (base.req (c.header.key winner)) (mode base (c.header.key winner))
      .full reply) :
    let t := Events.job c (scheduler xs) base
    let k := c.header.key winner
    let u := (k,reply) :: (k,Visible.word word) :: feed c [] xs
    complete t u ∧ u = fixed t := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨good,pkt⟩,rfl⟩,order⟩ := ok
  have chk := (ProbePacket.audit_iff l ns ps).mp pkt
  obtain ⟨a,b,first⟩ := checked_prefix c binding slot seed cores good chk order
  have second := (final_reads c good word).2
  rw [ite_eq_left pass] at second
  obtain ⟨z,past,_,win,_⟩ := join c good
  intro t k u
  suffices done : complete t u from ⟨done,full_play _ _ done⟩
  refine ⟨⟨⟨a,.probe,first,verify⟩,.full,second,full⟩,b,?_⟩
  change next c (scheduler xs) u = none
  unfold u
  cases reply <;> simp only [next,boundary,verified,Option.bind_eq_bind,Option.bind,past,win]

#print axioms probe
#print axioms genuine
#print axioms authenticated
#print axioms feed_length
#print axioms prefix_bound
#print axioms checked_prefix
#print axioms fixed_prefix
#print axioms checked_execution
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.RecordedRun
