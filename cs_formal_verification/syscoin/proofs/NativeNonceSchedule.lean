import Init

/-!
SYSCOIN. Predicate calls in a finite BLAKE2s search, following transcript/src/pow.rs
and gpu/hash/{src/pow.rs,src/blake2s/transcript.rs,native/hash.cuh,native/pow_search.cuh}.
Counter mode takes every atomic claim, including work in flight on other warps.
Grid mode takes the observed prefix length of each thread, in thread-index order.
CPU mode records one serial prefix or a prefix per worker, including losing work.
The CPU finalize_pow_result verification is a separate read of the chosen nonce.
This is an enumeration with multiplicity, independent of the winning nonce.
Mapping a launch to a complete log and interleaving these calls in transcript
order are external obligations. No termination or scheduler assumption supplies
a bound on the number of claims or the length of a prefix here.
-/
set_option autoImplicit false
namespace Ledger.NativeNonceSchedule

def chunkSteps (bits blocks : Nat) : Nat :=
  min 32 (max 1 (2 ^ min bits 63 / (blocks * 128) / 32))

theorem chunkSteps_range (bits blocks : Nat) :
    1 ≤ chunkSteps bits blocks ∧ chunkSteps bits blocks ≤ 32 := by
  unfold chunkSteps
  omega

/-- The counter guards are STOP, high-half multiplication and the exclusive nonce limit. -/
def attempts (limit steps i : Nat) : Nat :=
  let start := i * (steps * 32)
  if i < 2^63 ∧ start < 2^64 ∧ start < limit then min (steps * 32) (limit - start)
  else 0

def chunk (limit steps i : Nat) : List Nat :=
  (List.range (attempts limit steps i)).map fun offset => i * (steps * 32) + offset

/-- A complete chunk executes every step of every lane even after a hit.
In the partial chunk only the offsets below the remaining limit execute. -/
theorem chunk_iff (limit steps i n : Nat) :
    n ∈ chunk limit steps i ↔
      i < 2^63 ∧ i * (steps * 32) < 2^64 ∧ i * (steps * 32) < limit ∧
      ∃ step < steps, ∃ lane < 32,
        step * 32 + lane < limit - i * (steps * 32) ∧
        i * (steps * 32) + (step * 32 + lane) = n := by
  simp only [chunk, List.mem_map, List.mem_range, attempts]
  split
  · rename_i guard
    constructor
    · rintro ⟨offset, h, rfl⟩
      exact ⟨guard.1, guard.2.1, guard.2.2, offset / 32, by omega,
        offset % 32, by omega, by omega, by omega⟩
    · rintro ⟨_, _, _, step, hs, lane, hl, h, rfl⟩
      exact ⟨step * 32 + lane, by omega, rfl⟩
  · omega

/-- CPU uses the exclusive endpoint u64::MAX - 1 and 2^16 attempts per invocation. -/
def cpuLimit : Nat := 2^64 - 2
def cpuWidth : Nat := 2^16
def cpuRounds (workers : Nat) : Nat := cpuLimit / workers / cpuWidth
def cpuBase (workers w r : Nat) : Nat := (w + r * workers) * cpuWidth
def cpuNonce (workers w j : Nat) : Nat := cpuBase workers w (j / cpuWidth) + j % cpuWidth

theorem cpu_capacity (workers : Nat) : workers * (cpuRounds workers * cpuWidth) ≤ cpuLimit := by
  rw [Nat.mul_comm, cpuRounds]
  exact Nat.le_trans (Nat.mul_le_mul_right workers (Nat.div_mul_le_self _ _))
    (Nat.div_mul_le_self _ _)

/-- The floor-divided outer loop omits any incomplete final group of workers.
Its min guard therefore never truncates a scheduled CPU invocation. -/
theorem cpu_chunk {workers w r : Nat} (hw : w < workers) (hr : r < cpuRounds workers) :
    cpuBase workers w r + cpuWidth ≤ cpuLimit ∧
    min cpuWidth (cpuLimit - cpuBase workers w r) = cpuWidth := by
  have all := cpu_capacity workers
  rw [← Nat.mul_assoc, Nat.mul_comm workers] at all
  have endRound := Nat.mul_le_mul_right workers hr
  rw [Nat.succ_mul] at endRound
  have last : (w + r * workers + 1) * cpuWidth ≤ cpuLimit :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) all
  rw [Nat.succ_mul] at last
  exact ⟨last, Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ last))⟩

inductive Schedule where
  | serial (bits tried : Nat)
  | parallel (bits workers : Nat) (tried : List Nat)
  | counter (maxNonce chunkSteps : Nat) (claimed : List Nat)
  | grid (maxNonce blocks : Nat) (rounds : List Nat)

/-- In the unchecked grid branch the initial index and stride use u32.
Every observed addition must stay below the exclusive u64 limit. -/
def Schedule.Valid : Schedule → Prop
  | .serial bits tried => bits ≤ 16 ∧ tried ≤ cpuLimit
  | .parallel bits workers tried =>
    16 < bits ∧ bits ≤ 32 ∧ 0 < workers ∧ workers < 2^64 ∧ tried.length = workers ∧
    ∀ k ∈ tried, k ≤ cpuRounds workers * cpuWidth
  | .counter limit steps claimed =>
    limit < 2^64 ∧ 1 ≤ steps ∧ steps ≤ 32 ∧ ∀ i ∈ claimed, i < 2^64
  | .grid limit blocks rounds =>
    limit < 2^64 ∧ 0 < blocks ∧ blocks * 128 < 2^32 ∧ rounds.length = blocks * 128 ∧
    ∀ tid k, rounds[tid]? = some k → ∀ j < k, tid + j * (blocks * 128) < limit

private def prefixes (tried : List Nat) (nonce : Nat → Nat → Nat) : List Nat :=
  tried.zipIdx.flatMap fun (k, i) => (List.range k).map (nonce i)

def Schedule.candidates : Schedule → List Nat
  | .serial _ tried => List.range tried
  | .parallel _ workers tried => prefixes tried (cpuNonce workers)
  | .counter limit steps claimed => claimed.flatMap (chunk limit steps)
  | .grid _ blocks rounds => prefixes rounds fun tid j => tid + j * (blocks * 128)

def Schedule.count : Schedule → Nat
  | .serial _ tried => tried
  | .parallel _ _ tried => tried.sum
  | .counter limit steps claimed => (claimed.map (attempts limit steps)).sum
  | .grid _ _ rounds => rounds.sum

def Schedule.bound : Schedule → Nat
  | .serial _ tried => tried
  | .parallel _ _ tried => tried.length * tried.foldr max 0
  | .counter _ steps claimed => claimed.length * (steps * 32)
  | .grid _ _ rounds => rounds.length * rounds.foldr max 0

private theorem prefixes_iff (tried : List Nat) (nonce : Nat → Nat → Nat) (n : Nat) :
    n ∈ prefixes tried nonce ↔ ∃ i k, tried[i]? = some k ∧ ∃ j < k, nonce i j = n := by
  simp only [prefixes, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨k, i⟩, h, rest⟩
    exact ⟨i, k, List.mem_zipIdx_iff_getElem?.mp h, rest⟩
  · rintro ⟨i, k, h, rest⟩
    exact ⟨(k, i), List.mem_zipIdx_iff_getElem?.mpr h, rest⟩

theorem serial_iff (bits tried n : Nat) :
    n ∈ (Schedule.serial bits tried).candidates ↔ n < tried := List.mem_range

theorem parallel_iff (bits workers n : Nat) (tried : List Nat) :
    n ∈ (Schedule.parallel bits workers tried).candidates ↔
      ∃ w k, tried[w]? = some k ∧ ∃ j < k, cpuNonce workers w j = n :=
  prefixes_iff tried (cpuNonce workers) n

/-- Every logged worker step fits the corresponding Rust outer and inner loops. -/
theorem cpu_coordinate {bits workers w k j : Nat} {tried : List Nat}
    (valid : (Schedule.parallel bits workers tried).Valid)
    (worker : tried[w]? = some k) (step : j < k) :
    w < workers ∧ j / cpuWidth < cpuRounds workers ∧
    j % cpuWidth < min cpuWidth (cpuLimit - cpuBase workers w (j / cpuWidth)) ∧
    cpuNonce workers w j < cpuLimit := by
  obtain ⟨_, _, _, _, len, cap⟩ := valid
  obtain ⟨pos, _⟩ := List.getElem?_eq_some_iff.mp worker
  have hw : w < workers := len ▸ pos
  have hr := (Nat.div_lt_iff_lt_mul (by decide : 0 < cpuWidth)).mpr
    (Nat.lt_of_lt_of_le step (cap _ (List.mem_of_getElem? worker)))
  obtain ⟨last, full⟩ := cpu_chunk hw hr
  have off := Nat.mod_lt j (by decide : 0 < cpuWidth)
  exact ⟨hw, hr, full.symm ▸ off, Nat.lt_of_lt_of_le (Nat.add_lt_add_left off _) last⟩

theorem grid_iff (limit blocks n : Nat) (rounds : List Nat) :
    n ∈ (Schedule.grid limit blocks rounds).candidates ↔
      ∃ tid k, rounds[tid]? = some k ∧ ∃ j < k, tid + j * (blocks * 128) = n :=
  prefixes_iff rounds (fun tid j => tid + j * (blocks * 128)) n

/-- For a logged grid step, the u32 thread index and the round are
recoverable from the nonce. Initial index arithmetic also fits u32. -/
theorem grid_coordinate {limit blocks tid k j : Nat} {rounds : List Nat}
    (valid : (Schedule.grid limit blocks rounds).Valid)
    (thread : rounds[tid]? = some k) (step : j < k) :
    tid < 2^32 ∧ tid / 128 < blocks ∧ tid + j * (blocks * 128) < 2^64 ∧
    (tid + j * (blocks * 128)) % (blocks * 128) = tid ∧
    (tid + j * (blocks * 128)) / (blocks * 128) = j := by
  obtain ⟨fits, _, stride, len, safe⟩ := valid
  obtain ⟨pos, _⟩ := List.getElem?_eq_some_iff.mp thread
  have ht : tid < blocks * 128 := len ▸ pos
  refine ⟨Nat.lt_trans ht stride, by omega, Nat.lt_trans (safe tid k thread j step) fits, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  · rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]

theorem candidate_lt (s : Schedule) (valid : s.Valid) {n : Nat} (mem : n ∈ s.candidates) :
    n < 2^64 := by
  cases s with
  | serial bits tried =>
    exact Nat.lt_trans (Nat.lt_of_lt_of_le ((serial_iff bits tried n).mp mem) valid.2)
      (by decide : cpuLimit < 2^64)
  | parallel bits workers tried =>
    obtain ⟨w, k, h, j, hj, rfl⟩ := (parallel_iff bits workers n tried).mp mem
    exact Nat.lt_trans (cpu_coordinate valid h hj).2.2.2 (by decide : cpuLimit < 2^64)
  | counter limit steps claimed =>
    obtain ⟨i, _, h⟩ := List.mem_flatMap.mp mem
    obtain ⟨_, _, hi, step, _, lane, _, h, rfl⟩ := (chunk_iff limit steps i n).mp h
    exact Nat.lt_trans (by omega : i * (steps * 32) + (step * 32 + lane) < limit) valid.1
  | grid limit blocks rounds =>
    obtain ⟨tid, k, h, j, hj, rfl⟩ := (grid_iff limit blocks n rounds).mp mem
    exact Nat.lt_trans (valid.2.2.2.2 tid k h j hj) valid.1

theorem length_candidates (s : Schedule) : s.candidates.length = s.count := by
  cases s with
  | counter => simp [Schedule.candidates, Schedule.count, List.length_flatMap, chunk]
  | serial => simp [Schedule.candidates, Schedule.count]
  | parallel | grid =>
    simp only [Schedule.candidates, prefixes, Schedule.count, List.length_flatMap, List.length_map,
      List.length_range, List.zipIdx_map_fst]

theorem length_le (s : Schedule) : s.candidates.length ≤ s.bound := by
  rw [length_candidates]
  cases s with
  | counter limit steps claimed =>
    simp only [Schedule.count, Schedule.bound]
    induction claimed with
    | nil => simp
    | cons i rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (by simp only [attempts]; split <;> omega)
  | serial => exact Nat.le_refl _
  | parallel _ _ rounds | grid _ _ rounds =>
    simp only [Schedule.count, Schedule.bound]
    induction rounds with
    | nil => simp
    | cons k rest ih =>
      rw [List.sum_cons, List.length_cons, List.foldr_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))
        (Nat.le_max_left _ _)

/-- The per-worker maximum bounds the entire CPU launch, including chunks
started by peers that have not yet observed a result. -/
theorem parallel_bound {bits workers : Nat} {tried : List Nat}
    (valid : (Schedule.parallel bits workers tried).Valid) :
    (Schedule.parallel bits workers tried).bound ≤ cpuLimit := by
  obtain ⟨_, _, _, _, len, cap⟩ := valid
  rw [Schedule.bound, len]
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (cpu_capacity workers)
  clear len
  induction tried with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    rw [List.foldr_cons]
    exact Nat.max_le.mpr ⟨cap k (List.mem_cons_self ..),
      ih (fun t ht => cap t (List.mem_cons_of_mem _ ht))⟩

/-- The offset uniquely encodes a warp iteration and a lane without u32 wrap. -/
theorem lane_offset {steps step lane : Nat} (size : steps ≤ 32) (hs : step < steps)
    (hl : lane < 32) :
    step * 32 + lane < 2^32 ∧ (step * 32 + lane) / 32 = step ∧
    (step * 32 + lane) % 32 = lane := by omega

private theorem issued_range (limit steps issued : Nat) (fits : limit < 2^64)
    (before : issued ≤ 2^63) :
    (List.range issued).flatMap (chunk limit steps) =
      List.range (min limit (issued * (steps * 32))) := by
  induction issued with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega), Nat.succ_mul]
    by_cases room : i * (steps * 32) < limit
    · have start := Nat.lt_trans room fits
      have span : min limit (i * (steps * 32) + steps * 32) =
          i * (steps * 32) + min (steps * 32) (limit - i * (steps * 32)) := by omega
      rw [span, Nat.min_eq_right (Nat.le_of_lt room), List.range_add]
      simp [chunk, attempts, show i < 2^63 by omega, start, room]
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      simp [chunk, attempts, room]

/-- Before STOP, atomic claims form a prefix. Include all warps already
in flight, regardless of when each finishes. Later claims charge no calls. -/
theorem counter_prefix (limit steps issued : Nat) (stopped : List Nat)
    (fits : limit < 2^64) (before : issued ≤ 2^63) (after : ∀ i ∈ stopped, 2^63 ≤ i) :
    (Schedule.counter limit steps (List.range issued ++ stopped)).candidates =
      List.range (min limit (issued * (steps * 32))) := by
  have empty : stopped.flatMap (chunk limit steps) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    simp [chunk, attempts, Nat.not_lt.mpr (after i hi)]
  rw [Schedule.candidates, List.flatMap_append, empty, List.append_nil]
  exact issued_range limit steps issued fits before

#print axioms cpu_capacity
#print axioms cpu_chunk
#print axioms serial_iff
#print axioms parallel_iff
#print axioms cpu_coordinate
#print axioms parallel_bound
#print axioms chunkSteps_range
#print axioms lane_offset
#print axioms counter_prefix
#print axioms chunk_iff
#print axioms grid_iff
#print axioms grid_coordinate
#print axioms candidate_lt
#print axioms length_candidates
#print axioms length_le
end Ledger.NativeNonceSchedule
