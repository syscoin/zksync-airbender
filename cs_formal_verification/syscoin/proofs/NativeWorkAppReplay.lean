import NativeWorkAppWorkers
import NativeWorkAppRecommit

/-!
Rehash every issued candidate, including failures, in an isolated
Unrolled application search. The stored words determine the actual
replay only after checking them against the seed and nonce limbs.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open CPU.Bridge.Sequence
open CPU.Bridge.Sequence.Observed
open CPU.Bridge.Worker (encode)
open CPU.Bridge.Worker.RecordedRun
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte)
open Blocks.Concrete Blocks.WorkView
open CPU.Bridge.Worker.Events
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

def hashed (s : Seed) (p : ProbePacket.Packet) : Bool :=
  decide (p.raw = Statement.workSeed s p.lo p.hi 0 ∧
          p.passed = HashRead.passes p.raw 19)

def allProbes (s : Seed) (ops : List Op) : Bool :=
  let ps := Observed.packets ops
  decide (0 < ps.length ∧ ps.length ≤ (config s).size * (config s).cap) &&
    ps.all (hashed s)

def replay (s : Seed) (r : Run) (st ev : List Byte) (out : Words)
    (obs : List Observation) : Bool :=
  checkedDraw s r st ev out && audit s r obs && allProbes s (body (obs.drop 1))

variable {s : Seed} {r : Run} {ops : List Op} {obs : List Observation}
  {st ev : List Byte} {out : Words} {K : Type}

theorem split_replay (h : replay s r st ev out obs = true) :
    checkedDraw s r st ev out = true ∧ ∃ os,
      obs = .start 0 :: (os.map Observation.work ++ epilogue s r) ∧
      workers s r os = true ∧ allProbes s os = true := by
  simp only [replay,Bool.and_eq_true] at h
  obtain ⟨⟨d,a⟩,p⟩ := h
  obtain ⟨os,eq,good⟩ := exact_observations a
  have back : body (os.map Observation.work ++ epilogue s r) = os := by
    clear eq good
    induction os with
    | nil => rfl
    | cons u us ih => rw [List.map_cons,List.cons_append,body,ih]
  rw [eq,List.drop_succ_cons,List.drop_zero,back] at p
  exact ⟨d,os,eq,good,p⟩

theorem nonce_key (lo hi : Word) :
    encode (Statement.packedNonce lo hi) = Statement.nonce lo hi :=
  Fin.ext (Nat.mod_eq_of_lt (Statement.limbs lo hi).1)

noncomputable section

/-- An isolated memory search. Arbitrary scenario fields outside the
read interface have no effect on the resulting fixed history. -/
def memory (b : Scenario Blocks.Request K) : Scenario Blocks.Request K :=
  { b with req := id, test := fun j => NativeMemoryTrials.action (b.trace j) }

def reply (s : Seed) (lo hi : Word) :=
  Blocks.WorkView.active true .full (Statement.result s lo hi)

theorem first_lane (s : Seed) (lo hi : Word) :
    NativeRead (Statement.digest s,Statement.nonce lo hi) true .probe
      (.word (Statement.workSeed s lo hi 0).toNat) := by
  have rd := NativeRead.memory .probe s lo hi
  have h := native_read rd
  change _ = Visible.word (NativeSampler.DrawLayout.work (Statement.result s lo hi)) at h
  rw [NativeSampler.DrawLayout.work,Statement.concrete] at h
  exact h ▸ rd

variable (b : Scenario Blocks.Request K) {xs : List Input}

theorem genuine_probes (h : allProbes s ops = true) (sc : scan 0 0 1 [] ops = some xs) :
    Genuine (config s) (memory b) xs ∧
    (feed (config s) [] xs).length = (Observed.packets ops).length ∧
    0 < (Observed.packets ops).length ∧
    (Observed.packets ops).length ≤ (config s).size * (config s).cap := by
  have order := (Observed.projection sc).balance.1
  obtain ⟨bound,hashes⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,by rw [feed_length,order,List.length_map,List.length_nil,Nat.zero_add],
    of_decide_eq_true bound⟩
  intro w n v mem
  have inList : Input.issue w n v ∈ onlyIssues xs := List.mem_filter.mpr ⟨mem,rfl⟩
  rw [order] at inList
  obtain ⟨p,found,eq⟩ := List.mem_map.mp inList
  cases eq
  have ph := List.all_eq_true.mp hashes p found
  unfold hashed at ph
  change NativeRead (Statement.digest s,encode (Statement.packedNonce p.lo p.hi))
    true .probe (.word p.raw.toNat)
  rw [nonce_key,(of_decide_eq_true ph).1]
  exact first_lane _ _ _

def history (s : Seed) (r : Run) (xs : List Input) : Seen Blocks.Request :=
  let k := (config s).header.key r.winner.toNat
  (k,reply s r.lo r.hi) ::
    (k,Visible.word (Statement.workSeed s r.lo r.hi 0).toNat) :: feed (config s) [] xs

theorem rechecks (d : checkedDraw s r st ev out = true) :
    let k := (config s).header.key r.winner.toNat
    NativeRead ((memory b).req k) (mode (memory b) k) .probe
      (.word (Statement.workSeed s r.lo r.hi 0).toNat) ∧
    NativeRead ((memory b).req k) (mode (memory b) k) .full (reply s r.lo r.hi) := by
  have en := nonce_key r.lo r.hi
  have same : Statement.packedNonce r.lo r.hi = r.winner.toNat :=
    congrArg UInt64.toNat (launch_words d).2.2.1
  rw [same] at en
  have key : (config s).header.key r.winner.toNat =
      (Statement.digest s, Statement.nonce r.lo r.hi) := Prod.ext rfl en
  dsimp only
  rw [key]
  refine ⟨first_lane _ _ _,?_⟩
  have rd := NativeRead.memory .full s r.lo r.hi
  have h := native_read rd
  rw [h] at rd
  exact rd

def application (s : Seed) (xs : List Input) :=
  job (config s) (scheduler xs) (memory b)

theorem finish_replay (d : checkedDraw s r st ev out = true)
    (sc : scan 0 0 1 [] ops = some xs)
    (p : allProbes s ops = true) (ok : accept (config s) xs r.winner.toNat = true) :
    let t := application b s xs
    let h := history s r xs
    complete t h ∧ h = Blocks.Concrete.fixed t ∧ h.length = (Observed.packets ops).length + 2 := by
  obtain ⟨real,len,_,fits⟩ := genuine_probes b p sc
  obtain ⟨verify,full⟩ := rechecks b d
  have pass : (config s).pass (Statement.workSeed s r.lo r.hi 0).toNat = true :=
    decide_eq_true (launch_words d).2.2.2.2.2.2
  have reads := final_reads (config s) ok (Statement.workSeed s r.lo r.hi 0).toNat
  dsimp only at reads
  rw [ite_eq_left pass] at reads
  have size : (history s r xs).length = (Observed.packets ops).length + 2 := by
    rw [history,List.length_cons,List.length_cons,len]
  intro t h
  suffices done : complete t h from ⟨done,full_play _ _ done,size⟩
  have chk := ok
  unfold accept at chk
  split at chk
  · contradiction
  next q ran =>
    have prior := authenticated (config s) (q := initial (config s)) (h := []) (aligned xs)
      ran rfl trivial real
    refine ⟨⟨⟨prior,.probe,reads.1,verify⟩,.full,reads.2,full⟩,?_,?_⟩
    · rw [show h.length = _ from size]
      exact Nat.add_le_add_right fits 2
    · change next (config s) (scheduler xs) (history s r xs) = none
      simp only [history,reply,Blocks.WorkView.active,next,boundary,verified,
        Option.bind_eq_bind,Option.bind]

theorem fixed_replay (h : replay s r st ev out obs = true) :
    ∃ os xs, obs = .start 0 :: (os.map Observation.work ++ epilogue s r) ∧
      scan 0 0 1 [] os = some xs ∧
      onlyIssues xs = (Observed.packets os).map packetInput ∧
      complete (application b s xs) (history s r xs) ∧
      history s r xs = Blocks.Concrete.fixed (application b s xs) ∧
      (history s r xs).length = (Observed.packets os).length + 2 ∧
      ∀ (j : Fin 7) (i : Fin 6), out[j.val*6+i.val]? =
        some (reduceRaw (Statement.asWord
          (NativeSampler.DrawLayout.sample (Statement.result s r.lo r.hi) j.val i))) := by
  obtain ⟨d,os,eq,w,p⟩ := split_replay h
  obtain ⟨_,_,_,xs,_,sc,_,_,ok⟩ := exact_workers w
  obtain ⟨done,same,count⟩ := finish_replay b d sc p ok
  exact ⟨os,xs,eq,sc,(Observed.projection sc).balance.1,done,same,count,(tower_words d).2.2⟩

/-- Geometry is needed for the ideal memory action. The transcript
replay above neither uses nor supplies this premise. -/
theorem binding (s : Seed) (g : ∀ j, Geometry (b.trace (Statement.digest s,j)) 11) :
    CPU.Bridge.Worker.Binding (config s) (memory b) CPU.workers := by
  refine ⟨by change 2 ≤ 192; decide,by change 0 < 2; decide,?_,?_⟩
  · intro i lt
    unfold NativeWorkSchedule.limit at lt
    exact ⟨⟨rfl,g (encode i)⟩,rfl,Nat.mod_eq_of_lt (by omega : i < 2^64)⟩
  · intro _
    exact ⟨⟨rfl,g (encode CPU.Bridge.Worker.sentinel)⟩,rfl,rfl⟩

/-- For any fixed event scheduler. This includes cuts before the first
read and never filters tables on a winner or a successful execution. -/
theorem all_tables (s : Seed) (g : ∀ j, Geometry (b.trace (Statement.digest s,j)) 11)
    (sched : Schedule) (f : Blocks.Request → QueryOracle.Answer NativeMemoryTrials.space) :
    CPU.Bridge.Simulates (job (config s) sched (memory b)) CPU.workers f
      (plan (config s) sched) := by
  let inv := invariant (config s) sched (binding b s g)
  refine ⟨inv.holds,inv.init,?_⟩
  intro h xs j pref ok read
  obtain ⟨len,ys,step,advance⟩ := inv.progress pref ok read
  exact ⟨len,ys,step,advance (f j) (fun _ => rfl)⟩

/-- All points must be drawn from the same external scheduling coins.
The type of points should include every reachable decision across tables. -/
theorem causal_iff {P : Type} (visible : P → List CPU.Bridge.Worker.Events.Event)
    (choose : P → Turn) :
    (∃ sched : Schedule, ∀ p, sched (visible p) = choose p) ↔
    ∀ p q, visible p = visible q → choose p = choose q := by
  constructor
  · rintro ⟨sched,matchAt⟩ p q same
    rw [← matchAt p,← matchAt q,same]
  · intro causal
    classical
    refine ⟨fun h => if e : ∃ p, visible p = h then choose e.choose else .abort,?_⟩
    intro p
    dsimp only
    split
    · next e => exact causal _ _ e.choose_spec
    · next e => exact (e ⟨p,rfl⟩).elim

theorem hidden_choice :
    ¬ ∃ sched : Schedule, ∀ hidden : Bool,
      sched [.start] = if hidden then .run 0 else .run 1 := by
  rintro ⟨sched,h⟩
  have eq := (h true).symm.trans (h false)
  cases eq

/-- The family order in the Unrolled message, with the standalone
initialization sequence between the machines and delegations. -/
def layout : Fin 11 → Positions.Component :=
  ![⟨.add_sub_lui_auipc_mop,false⟩,⟨.jump_branch_slt,false⟩,⟨.shift_binop,false⟩,
    ⟨.unsigned_mul_div,false⟩,⟨.mem_word_only,false⟩,⟨.mem_subword_only,false⟩,
    ⟨.inits_and_teardowns,false⟩,⟨.blake2_with_extended_control,false⟩,
    ⟨.keccak_theta_rho,false⟩,⟨.keccak_column_parity,false⟩,⟨.keccak_chi5,false⟩]

variable (d : Emission.Table layout)

def trace11 := Rows.trace d (by decide)

theorem emitted11 : Positions.Both layout (trace11 d) :=
  d.both (Rows.decodes d (by decide))

theorem row_limit : rows (trace11 d) ≤ 738197537 := by
  refine (Positions.both_count (emitted11 d)).trans_eq ?_
  unfold Positions.Window
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide +kernel

def forTable : Scenario Blocks.Request K :=
  { b with trace := fun _ => trace11 d }

/-- One common set of pre-challenge rows and fixed external
scheduler choices. The production table extraction and transition
correspondence are separate obligations. -/
theorem across_tables {P : Type} (s : Seed)
    (visible : P → List CPU.Bridge.Worker.Events.Event) (choose : P → Turn)
    (consistent : ∀ p q, visible p = visible q → choose p = choose q) :
    ∃ sched : Schedule, (∀ p, sched (visible p) = choose p) ∧
      ∀ f, CPU.Bridge.Simulates (job (config s) sched (memory (forTable b d)))
        CPU.workers f (plan (config s) sched) := by
  obtain ⟨sched,ok⟩ := (causal_iff visible choose).mpr consistent
  exact ⟨sched,ok,all_tables _ s (fun _ => ⟨11,layout,le_rfl,emitted11 d⟩) sched⟩

/-- One owner and one set of observations. No table is filtered to
make its result agree with this particular BLAKE2s execution. -/
theorem owner_replay {ps : List ChunkEvidence.Packet} {flat : Words}
    {x : View} {a : ChunkEvidence.Piece} {row owner : Words}
    (cap : Recommit.read ps flat x = some a)
    (ok : verify ps row owner st ev out = some (x,r))
    (runOK : replay (seed x) r st ev out obs = true) :
    let s := Recommit.rebuilt x flat
    ∃ os xs, obs = .start 0 :: (os.map Observation.work ++ epilogue s r) ∧
      scan 0 0 1 [] os = some xs ∧
      complete (application (forTable b d) s xs) (history s r xs) ∧
      history s r xs = Blocks.Concrete.fixed (application (forTable b d) s xs) ∧
      (history s r xs).length = (Observed.packets os).length + 2 ∧
      out = Statement.challenges (Statement.workSeed s r.lo r.hi) ∧
      ∀ f, CPU.Bridge.Simulates (application (forTable b d) s xs)
        CPU.workers f (plan (config s) (scheduler xs)) := by
  have eq : seed x = Recommit.rebuilt x flat :=
    congrArg Blake.hashes.hash (Recommit.flat_cap cap).2.2.2
  rw [eq] at runOK
  obtain ⟨os,xs,record,sc,_,valid,same,n,_⟩ := fixed_replay (forTable b d) runOK
  exact ⟨os,xs,record,sc,valid,same,n,(Recommit.reproduced cap ok).2,
    all_tables (forTable b d) _ (fun _ => ⟨11,layout,le_rfl,emitted11 d⟩) (scheduler xs)⟩

theorem owner_count {x : View} {owner : Words} (h : decode owner = some x) :
    x.main.length + 1 + 1 + x.rest.length = (config (seed x)).header.components ∧
    x.blake.length = 8 ∧ x.init.length = 128 := by
  have shape := (canonical_owner h).2.2.1
  unfold geometry at shape
  obtain ⟨_,init,main,blake,rest⟩ := of_decide_eq_true shape
  have m := congrArg List.length main
  have n := congrArg List.length rest
  have k := congrArg List.length blake
  simp only [List.length_map,List.length_replicate] at m n k
  exact ⟨by rw [m,n]; rfl,k,init⟩

end

#print axioms owner_replay
#print axioms fixed_replay
#print axioms finish_replay
#print axioms genuine_probes
#print axioms rechecks
#print axioms nonce_key
#print axioms first_lane
#print axioms split_replay
#print axioms owner_count
#print axioms emitted11
#print axioms row_limit
#print axioms binding
#print axioms all_tables
#print axioms across_tables
#print axioms causal_iff
#print axioms hidden_choice
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
