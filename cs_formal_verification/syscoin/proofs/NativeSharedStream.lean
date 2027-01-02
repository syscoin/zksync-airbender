import NativeDigestReplies

/-!
SYSCOIN. One word-list oracle serves the two- and six-digest streams.
The exchange writes only the coordinates used by the visited roots.
On disjoint inputs the resulting transcript reconstructs the exchange,
including which roots were visited. Repeated requests reuse their slots.
This restricted strategy has no separate interface for arbitrary hash calls.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeSampler.DrawLayout NativeSampler.DrawLayout.Paired NativeSampler.Memory
open NativeMemoryTrials (Draw space)
open Finset QueryOracle QueryOracle.History FreshTrials
open scoped Classical
attribute [local irreducible] draws space NativeSampler.limit

variable {J : Type} {extra : Nat}

abbrev Request := Digest × Nonce
abbrev Table (extra : Nat) := Key extra → Digest
abbrev Log (J : Type) := Past J (Reply Draw)

def used (m : Bool) (i : Fin 6) : Prop := m = true ∨ i.val < 2

def address (e : Nat) (r : Request) (b : Batch) : Fin 6 → Key e :=
  Fin.cases (root e r.1 r.2) (fun i => link e (b i.castSucc))

def observe (m : Bool) (r : Request) (f : Table extra) (x : Raw) : Raw :=
  (fun i => if used m i then stream (tableHash f) r.1 r.2 i.val else x.1 i,x.2)

theorem observed_lookup (r : Request) (f : Table extra) (x : Raw) :
    let d := stream (tableHash f) r.1 r.2
    (reply false (observe false r f x)).val.1 = (work d,lookup d) := by
  rw [lookup_side]
  have a : used false 0 := Or.inr (by decide)
  have b : used false 1 := Or.inr (by decide)
  simp only [observe,a,b,↓reduceIte]
  rfl

theorem observed_memory (r : Request) (f : Table extra) (x : Raw) :
    (reply true (observe true r f x)).val.2 =
      (view (fun i => stream (tableHash f) r.1 r.2 i.val)).1 := by
  simp only [memory_side,observe,used,true_or,↓reduceIte]

theorem follows_stream (m : Bool) (r : Request) (f : Table extra) (b : Batch)
    (eq : ∀ i, used m i → f (address extra r b i) = b i) (i : Fin 6)
    (hi : used m i) : stream (tableHash f) r.1 r.2 i.val = b i := by
  induction i using Fin.induction with
  | zero => exact (lookup_prefix f r.1 r.2).1.trans (eq 0 hi)
  | succ i ih =>
    have prev : used m i.castSucc := by
      unfold used at *
      exact hi.imp_right fun h => Nat.lt_of_succ_lt h
    have first := ih prev
    rw [Fin.val_castSucc] at first
    rw [Fin.val_succ,(recurrence _ _ _ _).2,first]
    have step : tableHash f (List.ofFn (b i.castSucc)) = f (link extra (b i.castSucc)) := by
      rw [tableHash,dite_eq_left (by simp)]
      rfl
    exact step.trans (by simpa only [address,Fin.cases_succ] using eq i.succ hi)

variable (req : J → Request) (mode : J → Bool)
    (ask : Strategy J (Reply Draw)) (q : Nat)

def log (y : J → Raw) : Log J := Procedure.terminal ask (fun j => (answers mode y j).val) q []

def run (f : Table extra) (z : J → Raw) : Log J :=
  log mode ask q (fun j => observe (mode j) (req j) f (z j))

def visits (h : Log J) : Set (J × Fin 6) :=
  {p | p.1 ∈ h.map Prod.fst ∧ used (mode p.1) p.2}

def ptr (e : Nat) (y : J → Raw) (p : J × Fin 6) :=
  address e (req p.1) (y p.1).1 p.2

def Separate (e : Nat) (y : J → Raw) : Prop :=
  Set.InjOn (ptr req e y) (visits mode (log mode ask q y))

/-- Swap each visited digest with the word-list table entry it addresses.
The original table entries are retained to make the operation reversible. -/
def writeAt {I K A : Type} (cells : Set I) (p : I → K) (value : I → A)
    (f : K → A) (k : K) : A :=
  if h : ∃ i ∈ cells, p i = k then value h.choose else f k

theorem readAt {I K A : Type} {cells : Set I} {p : I → K} {value : I → A}
    {f : K → A} (inj : Set.InjOn p cells) {i : I} (m : i ∈ cells) :
    writeAt cells p value f (p i) = value i := by
  have yes : ∃ j ∈ cells, p j = p i := ⟨i,m,rfl⟩
  rw [writeAt,dite_eq_left yes,inj yes.choose_spec.1 m yes.choose_spec.2]

def install (f : Table extra) (y : J → Raw) : Table extra :=
  writeAt (visits mode (log mode ask q y)) (ptr req extra y) (fun p => (y p.1).1 p.2) f

def keep (f : Table extra) (y : J → Raw) (j : J) : Raw :=
  (fun i => if (j,i) ∈ visits mode (log mode ask q y) then f (ptr req extra y (j,i))
    else (y j).1 i,(y j).2)

theorem recoverBlock (f : Table extra) (y : J → Raw)
    (ok : Separate req mode ask q extra y) (j : J) (hj : j ∈ (log mode ask q y).map Prod.fst) :
    observe (mode j) (req j) (install req mode ask q f y) (keep req mode ask q f y j) = y j := by
  refine Prod.ext ?_ rfl
  funext i
  by_cases u : used (mode j) i
  · simp only [observe,ite_eq_left u]
    apply follows_stream _ _ _ _ _ _ u
    intro k hk
    exact readAt (f := f) (value := fun p => (y p.1).1 p.2) ok
      (i := (j,k)) ⟨hj,hk⟩
  · have skip : (j,i) ∉ visits mode (log mode ask q y) := fun mem => u mem.2
    simp only [observe,keep,ite_eq_right u,ite_eq_right skip]

theorem sameLog {A : Type} (next : Strategy J A) (a b : J → A) (n : Nat) (h : Past J A)
    (same : ∀ j ∈ (Procedure.terminal next a n h).map Prod.fst, b j = a j) :
    Procedure.terminal next b n h = Procedure.terminal next a n h := by
  classical
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    cases s : next h with
    | none => simp only [Procedure.terminal,s]
    | some j =>
      simp only [Procedure.terminal,s] at same ⊢
      have visited : j ∈ (Procedure.terminal next a n ((j,a j)::h)).map Prod.fst := by
        rw [← List.mem_toFinset,Procedure.keys]
        exact mem_union_right _ (by simp)
      rw [same j visited]
      exact ih _ same

theorem replay (f : Table extra) (y : J → Raw) (ok : Separate req mode ask q extra y) :
    run req mode ask q (install req mode ask q f y) (keep req mode ask q f y) =
      log mode ask q y := by
  apply sameLog
  intro j hj
  simp only [answers,recoverBlock req mode ask q f y ok j hj]

/-- Rebuild the independent block table at the end of the shared run. -/
def rebuild (g : Table extra) (z : J → Raw) (j : J) : Raw :=
  if j ∈ (run req mode ask q g z).map Prod.fst then observe (mode j) (req j) g (z j) else z j

theorem roundTrip (f : Table extra) (y : J → Raw) (ok : Separate req mode ask q extra y) :
    rebuild req mode ask q (install req mode ask q f y) (keep req mode ask q f y) = y := by
  funext j
  rw [rebuild,replay req mode ask q f y ok]
  split
  · exact recoverBlock req mode ask q f y ok _ ‹_›
  · rename_i skip
    refine Prod.ext ?_ rfl
    funext i
    have miss : (j,i) ∉ visits mode (log mode ask q y) := fun h => skip h.1
    simp only [keep,ite_eq_right miss]

def place (w : Table extra × (J → Raw)) :=
  (install req mode ask q w.1 w.2,keep req mode ask q w.1 w.2)

theorem reversible :
    Set.InjOn (place req mode ask q)
      {w : Table extra × (J → Raw) | Separate req mode ask q extra w.2} := by
  rintro ⟨f,y⟩ hf ⟨g,z⟩ hg eq
  change Separate req mode ask q extra y at hf
  change Separate req mode ask q extra z at hg
  have restore := congrArg (fun w => rebuild req mode ask q w.1 w.2) eq
  simp only [place,roundTrip req mode ask q f y hf,roundTrip req mode ask q g z hg] at restore
  subst z
  obtain ⟨same,other⟩ := Prod.mk.inj eq
  refine Prod.ext ?_ rfl
  funext k
  by_cases hit : ∃ p ∈ visits mode (log mode ask q y), ptr req extra y p = k
  · obtain ⟨⟨j,i⟩,mem,rfl⟩ := hit
    have paid := congrArg (fun t => (t j).1 i) other
    simpa only [keep,ite_eq_left mem] using paid
  · have untouched := congrFun same k
    simpa only [install,writeAt,dite_eq_right hit] using untouched

#print axioms observed_lookup
#print axioms observed_memory
#print axioms follows_stream
#print axioms readAt
#print axioms recoverBlock
#print axioms sameLog
#print axioms replay
#print axioms roundTrip
#print axioms reversible
end Ledger.NativeAdaptiveOracle.Blocks
end
