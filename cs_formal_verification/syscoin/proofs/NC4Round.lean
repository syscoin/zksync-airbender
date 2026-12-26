import NC4Walk

/-! Whole setup-oracle sibling projection for a list of 25-bit indices.
    The prover uses a zero-level marker for a repeated opening and the
    verifier uses a separate saved digest, even with a full sibling stack. -/
set_option autoImplicit false
namespace NC4.Sidecar.Stack
open Setup Path

abbrev Position := Nat × Nat

def checkDuplicate (i : Nat) (prev : Option Nat) (held : Option Digest) (d : Digest) : Bool :=
  if prev = some i then
    match held with
    | none => false
    | some x => decide (delta x d = 0)
  else held.isNone

theorem duplicate_iff (i : Nat) (prev : Option Nat) (held : Option Digest) (d : Digest) :
    checkDuplicate i prev held d = true ↔ held = (if prev = some i then some d else none) := by
  unfold checkDuplicate
  by_cases eq : prev = some i <;> cases held <;> simp [eq]
  exact delta_zero _ _

def restore (i : Nat) (prev : Option Nat) (s : List Nat) : Option (List Nat) :=
  if prev = some i then
    match s with
    | 0::t => some t
    | _ => none
  else some s

/-- `terminal` represents NO_NEXT_INDEX. Both 32- and 64-bit conventions
    are covered. Prover assertions are modeled as failure. -/
def emit (terminal : Nat) : List Nat → Option Nat → List Nat → Option (List Position)
  | [], _, levels => if levels.isEmpty then some [] else none
  | i::xs, prev, stack =>
    (restore i prev stack).bind fun levels =>
    let j := xs.headD terminal
    if j = i then emit terminal xs (some i) (0::levels)
    else
      let path := ship i j 21 0 levels
      (emit terminal xs (some i) path.2).map fun tail => (path.1.map fun l => (i,l)) ++ tail

/-- The answering hash is already in the leaf state at entry to the Rust
    routine. The empty final stack is checked as an extra postcondition. -/
def verify (terminal : Nat) (c : Compress) (u : Nodes) (opening : Nat → Digest) :
    List Nat → Option Nat → List Item → Option Digest → Plan Unit
  | [], _, s, held => if s.isEmpty && held.isNone then .done () else .reject
  | i::xs, prev, s, held =>
    if checkDuplicate i prev held (opening i) then
      let j := xs.headD terminal
      if j = i then verify terminal c u opening xs (some i) s (some (opening i))
      else
        climb c u i j (fun out => verify terminal c u opening xs (some i) out none)
          21 0 s (opening i)
    else .reject

def events (m : Tree) (ps : List Position) :=
  ps.flatMap (fun p => supplied m p.1 p.2)

def marker (prev : Option Nat) (i : Nat) (levels : List Nat) :=
  if prev = some i then 0::levels else levels

def pending (prev : Option Nat) (i : Nat) (d : Digest) :=
  if prev = some i then some d else none

theorem marker_ok (i : Nat) (prev : Option Nat) (levels : List Nat) :
    restore i prev (marker prev i levels) = some levels := by
  simp only [restore,marker]
  split <;> rfl

variable {m : Tree} {terminal : Nat}

theorem batch (m : Tree) (stop : 2^25 ≤ terminal) (xs : List Nat) (prev : Option Nat)
    (s : List Item) (fresh : prev ≠ some terminal)
    (indices : ∀ i ∈ xs, i < 2^25) (h : Good m (xs.headD terminal) 0 s) :
    ∃ ps, emit terminal xs prev (marker prev (xs.headD terminal) (s.map Item.level)) = some ps ∧
      Walk m.cache (verify terminal m.c m.u (fun i => onPath m i 0) xs prev s
        (pending prev (xs.headD terminal) (onPath m (xs.headD terminal) 0))) (events m ps) () := by
  induction xs generalizing prev s with
  | nil =>
    have ended := h.outside stop
    subst s
    refine ⟨[],?_,?_⟩
    · simp [emit,marker,List.headD,fresh]
    · simp [List.headD,pending,fresh,verify]
      exact Walk.done ()
  | cons i xs ih =>
    have idx : i < 2^25 := indices _ List.mem_cons_self
    have valid : ∀ a ∈ xs, a < 2^25 := fun a mem => indices _ (List.mem_cons_of_mem _ mem)
    have diff : some i ≠ some terminal := fun eq => by
      have := Option.some.inj eq
      omega
    change Good m i 0 s at h
    have ok : checkDuplicate i prev (pending prev i (onPath m i 0)) (onPath m i 0) = true :=
      (duplicate_iff ..).mpr rfl
    rw [List.headD_cons,emit,marker_ok,verify,ite_eq_left ok]
    by_cases same : xs.headD terminal = i
    · obtain ⟨ps,shipNext,validNext⟩ := ih (some i) s diff valid (same.symm ▸ h)
      simp only [marker,pending,same,ite_true] at shipNext validNext
      refine ⟨ps,?_,?_⟩
      · simpa only [Option.bind_some,same,ite_true] using shipNext
      · simp only [same,ite_true]
        exact validNext
    · obtain ⟨out,live,levels,asc⟩ := climb_ship (R := Unit) m i (xs.headD terminal) 0 21 s
          idx rfl h
      obtain ⟨ps,shipNext,validNext⟩ := ih (some i) out diff valid live
      have ne : some i ≠ some (xs.headD terminal) := fun eq => same (Option.some.inj eq).symm
      simp only [pending,marker,ite_eq_right ne] at shipNext validNext
      let route := ship i (xs.headD terminal) 21 0 (s.map Item.level)
      refine ⟨(route.1.map fun l => (i,l)) ++ ps,?_,?_⟩
      · simp only [Option.bind_some,ite_eq_right same,levels,shipNext,Option.map_some]
        rfl
      · rw [ite_eq_right same]
        unfold events
        rw [List.flatMap_append,List.flatMap_map]
        exact asc (fun st => verify terminal m.c m.u (fun a => onPath m a 0)
          xs (some i) st none) _ _ validNext


/-- The exact pruned sibling word stream emitted by flatten.rs, restricted
    to the setup oracle. Its retained form omits only successful cache hits. -/
def complete (m : Tree) (ps : List Position) : Words :=
  ps.flatMap fun p => List.ofFn (mate m p.1 p.2)

def short (m : Tree) (ps : List Position) : Words :=
  ps.flatMap fun p => if p.2 < 9 then List.ofFn (mate m p.1 p.2) else []

def receipt (m : Tree) (ps : List Position) : Receipt Unit :=
  ⟨(),events m ps,[]⟩

theorem words (m : Tree) (ps : List Position) :
    (receipt m ps).full = complete m ps ∧
    (receipt m ps).retained = short m ps ∧ (complete m ps).length = ps.length*8 := by
  have literal (ws : Words) :
      (ws.map Event.explicit).flatMap Event.all = ws ∧
      (ws.map Event.explicit).flatMap Event.kept = ws := by
    induction ws with
    | nil => exact ⟨rfl,rfl⟩
    | cons w ws ih => simp [Event.all,Event.kept,ih]
  simp only [Receipt.full,Receipt.retained,receipt,events,complete,short]
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    rw [List.flatMap_cons,List.flatMap_append,List.flatMap_append,ih.1,ih.2.1]
    simp only [List.flatMap_cons,List.length_append,List.length_ofFn,List.length_cons,
      ih.2.2,Nat.add_mul,Nat.one_mul,Nat.add_comm 8]
    unfold supplied
    split
    · simp only [List.flatMap_cons,Event.all,Event.kept,List.nil_append,
        (literal _).1,(literal _).2,and_self]
    · simp [Event.all,Event.kept]

theorem ship_size (i j n l : Nat) (levels : List Nat) :
    (ship i j n l levels).1.length ≤ n := by
  induction n generalizing l levels with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [ship]
    split
    · exact Nat.le_succ_of_le (ih _ _)
    · split
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih _ _)

theorem emitted_size (xs : List Nat) (prev : Option Nat)
    (levels : List Nat) {ps : List Position} (h : emit terminal xs prev levels = some ps) :
    ps.length ≤ xs.length*21 := by
  induction xs generalizing prev levels ps with
  | nil =>
    rw [emit] at h
    split at h
    · cases h
      exact Nat.le_refl _
    · cases h
  | cons i xs ih =>
    rw [emit,Option.bind_eq_some_iff] at h
    obtain ⟨stack,_,h⟩ := h
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    dsimp only at h
    split at h
    · exact Nat.le_trans (ih _ _ h) (Nat.le_add_right _ _)
    · obtain ⟨tail,t,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.length_append,List.length_map,Nat.add_comm]
      exact Nat.add_le_add (ih _ _ t) (ship_size _ _ _ _ _)

def program (terminal : Nat) (m : Tree) (xs : List Nat) :=
  verify terminal m.c m.u (fun i => onPath m i 0) xs none [] none

theorem round_walk (m : Tree) (stop : 2^25 ≤ terminal) (xs : List Nat)
    (indices : ∀ i ∈ xs, i < 2^25) :
    ∃ ps, emit terminal xs none [] = some ps ∧
      Walk m.cache (program terminal m xs) (events m ps) () := by
  obtain ⟨ps,out,w⟩ := batch m stop xs none [] (by simp) indices (.nil _)
  exact ⟨ps,out,w⟩

/-- The generated unified and BLAKE setup-oracle rounds fit this envelope.
    The bound here covers their projected sibling streams only. -/
theorem checked_round (m : Tree) (stop : 2^25 ≤ terminal) (xs : List Nat)
    (indices : ∀ i ∈ xs, i < 2^25) (size : xs.length ≤ 201) :
    ∃ ps, emit terminal xs none [] = some ps ∧ (complete m ps).length ≤ 33768 ∧
      replay m.cache true (program terminal m xs) (complete m ps) = some (receipt m ps) ∧
      replay m.cache false (program terminal m xs) (short m ps) = some (receipt m ps) := by
  obtain ⟨ps,out,w⟩ := round_walk m stop xs indices
  obtain ⟨full,cut,len⟩ := words m ps
  have length := emitted_size _ _ _ out
  have extent : (complete m ps).length ≤ 33768 := by omega
  have raw : replay m.cache true (program terminal m xs) (complete m ps) = some (receipt m ps) :=
    (accepted ..).mpr ⟨w,full.symm,rfl,by rw [full]; exact Nat.le_trans extent (by decide)⟩
  exact ⟨ps,out,extent,raw,cut ▸ (reconstruct raw).1⟩

#print axioms duplicate_iff
#print axioms marker_ok
#print axioms batch
#print axioms words
#print axioms ship_size
#print axioms emitted_size
#print axioms round_walk
#print axioms checked_round
end NC4.Sidecar.Stack
