import NativeStreamBlake

/-!
SYSCOIN. A deterministic caller can probe the work word, then ask for
the active challenge at the same key or move on. The projected log keeps
every visit, newest first, without revealing unused padding or the rest
of a probed stream. This is a pointwise simulation for a fixed hash table.
It does not replace the uniform table by a random model of BLAKE2s.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.WorkView
open NativeSampler.DrawLayout
open NativeMemoryTrials (Draw space)
open Finset QueryOracle FreshTrials NativeAttempts
open RetainedEpilogue.Unified
open scoped Classical
attribute [local irreducible] draws space NativeSampler.limit Statement.hash

inductive Read where
  | probe
  | full

inductive Visible where
  | word (value : Nat)
  | lookup (value : Nat × NativeSampler.LookupWork.Pair)
  | memory (value : Nat × Draw)

abbrev Seen (J : Type) := List (J × Visible)
abbrev Caller (J : Type) := Seen J → Option (J × Read)

def reveal (m : Bool) (k : Read) (x : Reply Draw) : Visible :=
  match k,m with
  | .probe,false => .word x.1.1
  | .probe,true => .word x.2.1
  | .full,false => .lookup x.1
  | .full,true => .memory x.2

def active (m : Bool) (k : Read) (d : NativeSampler.DrawLayout.Stream) : Visible :=
  match k,m with
  | .probe,_ => .word (work d)
  | .full,false => .lookup (work d,lookup d)
  | .full,true => .memory (NativeSampler.Memory.view (fun i => d i.val)).1

variable {J : Type} {e : Nat}

def atHash (req : J → Request) (mode : J → Bool) (H : Hash) (j : J) (k : Read) :=
  active (mode j) k (stream H (req j).1 (req j).2)

theorem observed (m : Bool) (k : Read) (r : Request) (f : Table e) (z : Raw) :
    reveal m k (reply m (observe m r f z)).val =
      active m k (stream (Paired.tableHash f) r.1 r.2) := by
  cases k <;> cases m
  · exact congrArg (fun x : Nat × NativeSampler.LookupWork.Pair => Visible.word x.1)
      (observed_lookup r f z)
  · exact congrArg (fun x : Nat × Draw => Visible.word x.1) (observed_memory r f z)
  · exact congrArg Visible.lookup (observed_lookup r f z)
  · exact congrArg Visible.memory (observed_memory r f z)

/-- A probe needs just word zero of the root. No chained address is read. -/
theorem root_word (m : Bool) (r : Request) (f : Table e) (z : Raw) :
    reveal m .probe (reply m (observe m r f z)).val =
      .word (f (Paired.root e r.1 r.2) 0).val := by
  rw [observed]
  change Visible.word (stream (Paired.tableHash f) r.1 r.2 0 0).val = _
  rw [(Paired.lookup_prefix f r.1 r.2).1]

variable (mode : J → Bool) (next : Caller J)

/-- Recover the caller's choice of read depth from its earlier visible
history. The default only totalizes projection on logs past a stop. -/
def project : Log J → Seen J
  | [] => []
  | (j,x) :: h =>
    let prior := project h
    let k := ((next prior).map Prod.snd).getD .probe
    (j,reveal (mode j) k x) :: prior

def lift : Strategy J (Reply Draw) :=
  fun h => (next (project mode next h)).map Prod.fst

theorem shape (h : Log J) :
    (project mode next h).map Prod.fst = h.map Prod.fst ∧
    (project mode next h).length = h.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons p h ih =>
    obtain ⟨j,x⟩ := p
    simp only [project,List.map_cons,List.length_cons,ih.1,ih.2,and_self]

def play (read : J → Read → Visible) : Nat → Seen J → Seen J
  | 0, h => h
  | n+1, h =>
    match next h with
    | none => h
    | some (j,k) => play read n ((j,read j k) :: h)

theorem simulate (a : J → Reply Draw) (read : J → Read → Visible)
    (same : ∀ j k, reveal (mode j) k (a j) = read j k) (q : Nat) (h : Log J) :
    project mode next (Procedure.terminal (lift mode next) a q h) =
      play next read q (project mode next h) := by
  induction q generalizing h with
  | zero => rfl
  | succ n ih =>
    cases step : next (project mode next h) with
    | none => simp only [Procedure.terminal,lift,play,step,Option.map_none]
    | some p =>
      obtain ⟨j,k⟩ := p
      rw [Procedure.terminal,play]
      simp only [lift,step,Option.map_some]
      rw [ih]
      simp only [project,step,Option.map_some,Option.getD_some,same]

variable (req : J → Request) (q : Nat)

theorem shared (f : Table e) (z : J → Raw) :
    project mode next (run req mode (lift mode next) q f z) =
      play next (atHash req mode (Paired.tableHash f)) q [] :=
  simulate mode next (fun j => (reply (mode j) (observe (mode j) (req j) f (z j))).val)
    _ (fun j k => observed (mode j) k (req j) f (z j)) q []

/-- On the shared experiment the visible event is independent of padding. -/
theorem events [Fintype J] (bad : Seen J → Prop) :
    sharedBad req mode (lift mode next) q e (fun h => bad (project mode next h)) =
      (univ.filter fun f : Table e => bad (play next (atHash req mode (Paired.tableHash f)) q [])) ×ˢ
        (univ : Finset (J → Raw)) := by
  ext w
  simp only [sharedBad,mem_filter,mem_product,mem_univ,shared,true_and,and_true]

theorem blake (test : J → Action space) (z : J → Raw) :
    project (modeOf ∘ test) next (blakeLog req test (lift (modeOf ∘ test) next) q e z) =
      play next (atHash req (modeOf ∘ test) Statement.hash) q [] := by
  have same : atHash req (modeOf ∘ test) (Paired.tableHash (pin e Statement.hash)) =
      atHash req (modeOf ∘ test) Statement.hash := by
    funext j k
    rw [atHash,atHash,pinned]
  rw [blakeLog,shared,same]

#print axioms observed
#print axioms root_word
#print axioms shape
#print axioms simulate
#print axioms shared
#print axioms events
#print axioms blake
end Ledger.NativeAdaptiveOracle.Blocks.WorkView
end
