import NativeWorkAppDenseDomain

/-!
Exact positive-length gated draws on the shared oracle. The first
block reuses the root. Every later address is the preceding digest.
Repeated addresses are left in the trace and share their answer.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLinks
open RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open NativeSampler.DrawLayout (Digest Nonce)
open NativeSampler.DrawLayout.Paired (Key tableHash root link)
open DenseDispatch (Oracle concrete)
open DenseDriver (Exposure Fits)
open HashRead (Block)
attribute [local irreducible] Blake.hashes Statement.hash Fintype.card

variable {e : Nat}

def rootInput (s : Seed) (l h : Word) := List.ofFn s ++ [l,h]

def path (H : Oracle) (k : Words) : Nat → Words
  | 0 => k
  | i+1 => List.ofFn (H (path H k i))

def block (H : Oracle) (k : Words) (i : Nat) := H (path H k i)

def reads (H : Oracle) (k : Words) (n : Nat) : List Exposure :=
  (List.range n).map fun i => .full (path H k i) (block H k i)

theorem read_size (H : Oracle) (k : Words) (n : Nat) : (reads H k n).length = n := by
  simp [reads]

theorem issued {i n : Nat} (H : Oracle) (k : Words) (lt : i < n) :
    (reads H k n)[i]? = some (.full (path H k i) (block H k i)) := by
  rw [reads,List.getElem?_map,List.getElem?_range lt]
  rfl

theorem layout (H : Oracle) (k : Words) (n : Nat) :
    (reads H k (n+1)).map DenseDriver.partialKey =
      k :: (List.range n).map (fun i => List.ofFn (block H k i)) := by
  rw [reads,List.range_succ_eq_map,List.map_cons,List.map_cons,List.map_map,List.map_map]
  rfl

theorem input (e : Nat) (s : Seed) (l h : Word) :
    DenseDomain.address (root e (Statement.digest s) (Statement.nonce l h)) =
      rootInput s l h := by
  rw [DenseDomain.address,root,NativeSampler.DrawLayout.Paired.recover,Statement.input]
  rfl

theorem child (e : Nat) (d : Digest) :
    DenseDomain.address (link e d) = List.ofFn (fun i => Statement.asWord (d i)) := by
  rw [DenseDomain.address,link,NativeSampler.DrawLayout.Paired.recover,List.map_ofFn]
  rfl

theorem on_table (f : Blocks.Table e) (s : Seed) (l h : Word) (i : Nat) :
    block (DenseDomain.oracle f) (rootInput s l h) i =
      fun j => Statement.asWord (NativeSampler.DrawLayout.stream (tableHash f)
        (Statement.digest s) (Statement.nonce l h) i j) := by
  induction i with
  | zero =>
    funext j
    rw [block,path,← input e,DenseDomain.read,
      (NativeSampler.DrawLayout.Paired.lookup_prefix f _ _).1]
  | succ i ih =>
    let d := NativeSampler.DrawLayout.stream (tableHash f) (Statement.digest s) (Statement.nonce l h) i
    change DenseDomain.oracle f
      (List.ofFn (block (DenseDomain.oracle f) (rootInput s l h) i)) = _
    rw [ih,← child e d]
    funext j
    rw [DenseDomain.read,(NativeSampler.DrawLayout.recurrence _ _ _ i).2]
    conv_rhs => rw [tableHash,dite_eq_left (by simp)]
    rfl

theorem physical (s : Seed) (l h : Word) (i : Nat) :
    block concrete (rootInput s l h) i = (Statement.advance (Statement.workSeed s l h) i).get := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change concrete (List.ofFn (block concrete (rootInput s l h) i)) = _
    rw [ih,Statement.step]
    rfl

theorem recorded {x : DenseGates.Site} (ok : DenseGates.Valid x)
    {i : Nat} (lt : i < x.slot.blocks) (j : Fin 8) :
    x.raw[8*i+j.val]? = some (block concrete (rootInput x.source.seed x.lo x.hi) i j) := by
  rw [physical,← DenseGates.Site.digest]
  have eq := congrArg Prod.fst ok.draw
  rw [show x.raw = _ from eq]
  exact Statement.draw_at _ _ _ _ lt

theorem sound (H : Oracle) (k : Words) (n : Nat) : Fits H (reads H k n) := by
  intro a m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  rfl

theorem stable {H G : Oracle} {k : Words} {n : Nat}
    (consistent : Fits G (reads H k n)) {i : Nat} (bound : i < n) :
    path G k i = path H k i ∧ block G k i = block H k i := by
  have same : ∀ j < n, G (path H k j) = block H k j := fun j h =>
    consistent _ (List.mem_of_getElem? (issued H k h))
  induction i with
  | zero => exact ⟨rfl,same 0 bound⟩
  | succ i ih =>
    have eq : path G k (i+1) = path H k (i+1) := congrArg List.ofFn (ih (by omega)).2
    refine ⟨eq,?_⟩
    rw [block,eq]
    exact same _ bound

theorem preserve {H G : Oracle} {k : Words} {n : Nat} :
    reads G k n = reads H k n ↔ Fits G (reads H k n) := by
  constructor
  · intro eq
    rw [← eq]
    exact sound _ _ _
  · intro fits
    unfold reads
    apply List.map_congr_left
    intro i hi
    obtain ⟨a,b⟩ := stable fits (List.mem_range.mp hi)
    rw [a,b]

def links (H : Oracle) (k : Words) (n : Nat) :=
  (List.range n).map fun i => path H k (i+1)

theorem widths (H : Oracle) (k : Words) (n : Nat) :
    (links H k n).length = n ∧ ∀ a ∈ links H k n, a.length = 8 := by
  refine ⟨by simp [links],?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  rw [path,List.length_ofFn]

theorem itinerary (H : Oracle) (k : Words) (n : Nat) :
    reads H k (n+1) = .full k (H k) ::
    (links H k n).map (fun a => .full a (H a)) := by
  rw [reads,List.range_succ_eq_map,List.map_cons,List.map_map,links,List.map_map]
  rfl

abbrev Plan := List (Words × Nat)

def full (H : Oracle) (p : Plan) := p.map fun a => reads H a.1 (a.2+1)

def children (H : Oracle) (p : Plan) := p.flatMap fun a => links H a.1 a.2

theorem lengths (H : Oracle) (p : Plan) :
    (children H p).length = (p.map Prod.snd).sum ∧ ∀ a ∈ children H p, a.length = 8 := by
  induction p with
  | nil => simp [children]
  | cons x p ih =>
    rw [children,List.flatMap_cons,List.length_append,(widths _ _ _).1,
      List.map_cons,List.sum_cons]
    exact ⟨congrArg (x.2 + ·) ih.1,fun a h => (List.mem_append.mp h).elim
      ((widths _ _ _).2 a) (ih.2 a)⟩

theorem consistent (H : Oracle) (p : Plan) : Fits H (full H p).flatten := by
  intro a h
  obtain ⟨xs,mem,m⟩ := List.mem_flatten.mp h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  exact sound _ _ _ _ m

theorem full_eq {H G : Oracle} {p : Plan} :
    full G p = full H p ↔ Fits G (full H p).flatten := by
  constructor
  · intro eq
    rw [← eq]
    exact consistent _ _
  · intro fits
    apply List.map_congr_left
    intro x hx
    apply preserve.mpr
    exact fun a ha => fits a (List.mem_flatten.mpr
      ⟨_,List.mem_map_of_mem (f := fun b : Words × Nat => reads H b.1 (b.2+1)) hx,ha⟩)

#print axioms read_size
#print axioms issued
#print axioms layout
#print axioms input
#print axioms child
#print axioms on_table
#print axioms physical
#print axioms recorded
#print axioms sound
#print axioms stable
#print axioms preserve
#print axioms widths
#print axioms itinerary
#print axioms lengths
#print axioms consistent
#print axioms full_eq

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseLinks
