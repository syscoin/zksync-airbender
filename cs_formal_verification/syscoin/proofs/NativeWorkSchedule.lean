import Std

/-!
SYSCOIN. CPU work accounting for transcript/src/pow.rs. Each worker tests
a prefix of its own sequence of blocks, possibly ending in a partial block.
The lengths include all calls to pow_challenge_matches, even on losing
workers. Rechecks include the call made by finalize_pow_result on success.
Worker order is for counting only. Actual interleavings may differ.
-/
set_option autoImplicit false
namespace Ledger.NativeWorkSchedule

def limit : Nat := 2^64 - 2
def rounds (workers : Nat) := limit / workers / 65536

def nonce (workers worker i : Nat) :=
  (worker + i / 65536 * workers) * 65536 + i % 65536

theorem nonce_injective {workers w v i j : Nat} (hw : w < workers) (hv : v < workers)
    (h : nonce workers w i = nonce workers v j) : w = v ∧ i = j := by
  unfold nonce at h
  have block : w + i / 65536 * workers = v + j / 65536 * workers := by omega
  have eq := congrArg (fun n => n % workers) block
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hv] at eq
  subst v
  have same := Nat.eq_of_mul_eq_mul_right (by omega : 0 < workers) (Nat.add_left_cancel block)
  omega

/-- Every permitted round fits a whole block below the exclusive source bound. -/
theorem block_bound {workers worker r : Nat} (hw : worker < workers)
    (hr : r < rounds workers) :
    (worker + r * workers) * 65536 + 65536 ≤ limit := by
  have le := Nat.mul_le_mul_right workers (show r + 1 ≤ rounds workers from hr)
  rw [Nat.succ_mul] at le
  have cap : rounds workers * workers * 65536 ≤ limit := by
    rw [Nat.mul_assoc,rounds,Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  rw [← Nat.succ_mul,Nat.add_comm worker,Nat.succ_eq_add_one,Nat.add_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right 65536 (Nat.le_trans (Nat.add_le_add_left hw _) le)) cap

theorem nonce_bound {workers worker i : Nat} (hw : worker < workers)
    (hi : i < rounds workers * 65536) : nonce workers worker i < limit := by
  have h := block_bound hw ((Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)).mpr hi)
  unfold nonce
  omega

private def visits (workers worker : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns => (List.range n).map (nonce workers worker) ++ visits workers (worker+1) ns

def candidates (prefixes : List Nat) := visits prefixes.length 0 prefixes
def requests (prefixes rechecks : List Nat) := candidates prefixes ++ rechecks

private theorem visits_length (workers worker : Nat) (ns : List Nat) :
    (visits workers worker ns).length = ns.sum := by
  induction ns generalizing worker with
  | nil => rfl
  | cons n ns ih => simp [visits,ih]

theorem length_candidates (prefixes : List Nat) : (candidates prefixes).length = prefixes.sum :=
  visits_length _ _ _

theorem length_requests (prefixes rechecks : List Nat) :
    (requests prefixes rechecks).length = prefixes.sum + rechecks.length := by
  rw [requests,List.length_append,length_candidates]

private theorem visits_mem {workers worker x : Nat} {ns : List Nat} :
    x ∈ visits workers worker ns ↔
      ∃ j, ∃ hj : j < ns.length, ∃ i, i < ns[j] ∧ nonce workers (worker+j) i = x := by
  induction ns generalizing worker with
  | nil => simp [visits]
  | cons n ns ih =>
    rw [visits,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨i,hi,rfl⟩ | ⟨j,hj,i,hi,rfl⟩)
      · exact ⟨0,by simp,i,List.mem_range.mp hi,rfl⟩
      · exact ⟨j+1,by simp [hj],i,hi,by rw [show worker + (j+1) = worker + 1 + j by omega]⟩
    · rintro ⟨_|j,hj,i,hi,rfl⟩
      · exact .inl ⟨i,List.mem_range.mpr hi,rfl⟩
      · exact .inr ⟨j,by simpa using hj,i,hi,by rw [show worker + 1 + j = worker + (j+1) by omega]⟩

theorem mem_candidates {prefixes : List Nat} {x : Nat} :
    x ∈ candidates prefixes ↔ ∃ w, ∃ hw : w < prefixes.length,
      ∃ i, i < prefixes[w] ∧ nonce prefixes.length w i = x := by
  simp only [candidates,visits_mem,Nat.zero_add]

theorem candidates_bound {prefixes : List Nat} {x : Nat}
    (ok : ∀ n ∈ prefixes, n ≤ rounds prefixes.length * 65536)
    (mem : x ∈ candidates prefixes) : x < limit := by
  obtain ⟨w,hw,i,hi,rfl⟩ := mem_candidates.mp mem
  exact nonce_bound hw (Nat.lt_of_lt_of_le hi (ok _ (List.getElem_mem hw)))

private theorem visits_nodup {workers worker : Nat} (ns : List Nat)
    (ok : worker + ns.length ≤ workers) : (visits workers worker ns).Nodup := by
  induction ns generalizing worker with
  | nil => simp [visits]
  | cons n ns ih =>
    rw [List.length_cons] at ok
    have hw : worker < workers := by omega
    rw [visits,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ?_,ih (by omega),?_⟩
    · exact List.Pairwise.imp (fun ne eq => ne (nonce_injective hw hw eq).2) List.nodup_range
    · intro a ha b hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,hj,k,_,rfl⟩ := visits_mem.mp hb
      intro eq
      have := (nonce_injective hw (by omega) eq).1
      omega

theorem candidates_nodup (prefixes : List Nat) : (candidates prefixes).Nodup :=
  visits_nodup _ (by simp)

theorem serial (n : Nat) : candidates [n] = List.range n := by
  have h : nonce 1 0 = id := by
    funext i
    simp only [nonce,Nat.mul_one,Nat.zero_add,id_eq]
    omega
  simp [candidates,visits,h]

/-- Model a fixed interleaving by its observed block-stop decisions.
The successful probe is issued before the worker exits. A worker that
observes a stop at the next block does not issue that block's first probe. -/
def scan (stop wins : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if x % 65536 == 0 && stop x then []
    else if wins x then [x] else x :: scan stop wins xs

private theorem scan_prefix (stop wins : Nat → Bool) (xs : List Nat) :
    (scan stop wins xs).IsPrefix xs := by
  induction xs with
  | nil => exact List.prefix_refl _
  | cons x xs ih =>
    rw [scan,List.prefix_cons_iff]
    split
    · exact .inl rfl
    split
    · exact .inr ⟨[],rfl,List.nil_prefix⟩
    · exact .inr ⟨_,rfl,ih⟩

theorem scanned (stop wins : Nat → Bool) (stride : Nat → Nat) (n : Nat) :
    let log := scan stop wins ((List.range n).map stride)
    log.length ≤ n ∧ log = (List.range log.length).map stride := by
  let xs := (List.range n).map stride
  let log := scan stop wins xs
  have pref := scan_prefix stop wins xs
  have len : log.length ≤ n := by simpa only [xs,List.length_map,List.length_range] using pref.length_le
  have take : xs.take log.length = log := by
    obtain ⟨tail,eq⟩ := pref
    change log ++ tail = xs at eq
    rw [← eq,List.take_left]
  rw [show xs = (List.range n).map stride from rfl,← List.map_take,List.take_range,
    Nat.min_eq_left len] at take
  exact ⟨len,take.symm⟩

/-- One list per worker. A worker can return the empty list. -/
def workersLog (workers w : Nat) (stop wins : Nat → Bool) : Nat → List (List Nat)
  | 0 => []
  | count+1 =>
    scan stop wins ((List.range (rounds workers * 65536)).map (nonce workers w)) ::
      workersLog workers (w+1) stop wins count

private theorem logs (workers w : Nat) (stop wins : Nat → Bool) (count : Nat) :
    let paths := workersLog workers w stop wins count
    paths.length = count ∧ paths.flatten = visits workers w (paths.map List.length) ∧
      ∀ n ∈ paths.map List.length, n ≤ rounds workers * 65536 := by
  induction count generalizing w with
  | zero => exact ⟨rfl,rfl,by simp [workersLog]⟩
  | succ count ih =>
    obtain ⟨len,tail,small⟩ := ih (w+1)
    obtain ⟨bound,head⟩ := scanned stop wins (nonce workers w) (rounds workers * 65536)
    simp only [workersLog,List.length_cons,List.flatten_cons,List.map_cons,visits]
    exact ⟨congrArg Nat.succ len,by rw [tail]; exact congrArg (· ++ _) head,
      fun n hn => (List.mem_cons.mp hn).elim (fun eq => eq.symm ▸ bound) (small n)⟩

/-- The prefix lengths reconstruct all issued candidates up to worker
interleaving. This holds for either publication policy and on exhaustion. -/
theorem parallel (workers : Nat) (stop wins : Nat → Bool) :
    let paths := workersLog workers 0 stop wins workers
    let ns := paths.map List.length
    paths.flatten = candidates ns ∧ (∀ n ∈ ns, n ≤ rounds workers * 65536) := by
  obtain ⟨len,eq,small⟩ := logs workers 0 stop wins workers
  exact ⟨by dsimp only [candidates]; rw [List.length_map,len]; exact eq,small⟩

/-- Keep one winner. Every other candidate is discarded, including concurrent
successes. Rechecking the winner still consumes a request. -/
theorem discarded {prefixes log : List Nat} {winner : Nat}
    (order : log.Perm (candidates prefixes)) (won : winner ∈ log) :
    (log.erase winner).length + 1 = prefixes.sum ∧ winner ∉ log.erase winner ∧
      (log ++ [winner]).length = prefixes.sum + 1 := by
  have len := order.length_eq.trans (length_candidates prefixes)
  have pos := List.length_pos_of_mem won
  have distinct := order.nodup_iff.mpr (candidates_nodup prefixes)
  rw [List.length_erase_of_mem won,List.length_append,List.length_singleton]
  exact ⟨by omega,distinct.not_mem_erase,by omega⟩

#print axioms nonce_injective
#print axioms block_bound
#print axioms nonce_bound
#print axioms length_candidates
#print axioms length_requests
#print axioms mem_candidates
#print axioms candidates_bound
#print axioms candidates_nodup
#print axioms serial
#print axioms scanned
#print axioms parallel
#print axioms discarded
end Ledger.NativeWorkSchedule
