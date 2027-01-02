import NativeWorkAppDenseProposal

/-!
Connect both worker returns to the actual batch and fold verifier.
The generated fold packet does not depend on the fold nonce. Only
the explicit successful branch crosses the commitment boundary.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseConnection
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open Blocks.Concrete
open DenseDispatch (concrete low high)
open DenseJournal (search)
open DenseHarvest (answer)
open DenseProposal (work packet blank)
open DenseInsertion (result prepare advance)
open DenseOpening (resume)
open DenseWhir (Fold)
open DenseGkr (Cursor)
open DenseVectors (Col)
open DenseBatch (gamma)
open DenseQuadratic (truth)
open DensePassage (Physical)
open DenseStandard (Context)
local notation "dec6" => Host.Tower.decode

def next (f : Fold) (xs : Words) (k : Nat) :=
  DenseInsertion.advance f f.z.tail xs (low k) (high k) 7

def before (f : Fold) (xs : Words) (k : Nat) :=
  prepare f xs (low k) (high k) 7

variable {t : Col} {f : Fold} {k n : Nat} {d b : Seed} {xs : Words}

theorem from_worker (win : answer (search (work f xs) concrete).value = some (k,b)) :
    (next f xs k).s.seed = b ∧ HashRead.passes ((result f.s xs (low k) (high k) 7).seed 0) 7 = true := by
  obtain ⟨eq,h⟩ := DenseHarvest.concrete_return (show 7 ≤ 16 by decide) win
  subst b
  exact ⟨rfl,h⟩

theorem nonempty (p : List Elem) (dim : p.length = 24) :
    p = p.headD Ext.zero :: p.tail := by
  cases p with
  | nil => contradiction
  | cons => rfl

noncomputable section

def Success (t : Col) (f : Fold) (k : Nat) (b : Seed) :=
  let xs := packet t f
  let g := next f xs k
  let a := gamma b
  DenseWhir.foldOne 7 (before f xs k,[]) = some (g,[a]) ∧ g.s.seed = b ∧
    Host.good g.claim ∧ dec6 g.claim = truth (dec6 ∘ DenseParabola.fold t a) g

theorem exact_fold (dim : f.z.length = 24) (bound : f.s.c.pos < 2^32)
    (hc : Host.good f.claim) (h : dec6 f.claim = truth (dec6 ∘ t) f)
    (win : answer (search (work f (packet t f)) concrete).value = some (k,b)) :
    Success t f k b := by
  have shape := nonempty f.z dim
  obtain ⟨eq,pass⟩ := from_worker (f := f) (xs := packet t f) win
  subst b
  refine ⟨?_,rfl,DenseInsertion.carry (f := f) shape t (low k) (high k) 7⟩
  exact DenseInsertion.round_trip (f := f) (xs := packet t f) (bits := 7)
    (lo := low k) (hi := high k) shape [] bound (DenseProposal.width t f)
    (DenseParabola.reduced _ _ _ _) (DenseParabola.accepts shape hc h) pass

variable {v : View} {e : Words} {a : Layer} {c : Cursor} {ctx : Context}

theorem inserted (p : Physical ctx a) (dim : a.point.length = 24)
    (batch : answer (search ⟨a.seed,11⟩ concrete).value = some (n,d))
    (v : View) (e : Words) (c : Cursor) (xs : Words) (k : Nat) :
    let f := resume v e a c n d
    let w := before f xs k
    DenseWhir.begin? v e 0 0 (DenseOpening.start v e a w.s.c n) = some w :=
  DenseOpening.verify p.1 dim batch v e (before (resume v e a c n d) xs k).s.c

theorem cursor (v : View) (e : Words) (a : Layer) (c : Cursor)
    (n k : Nat) (d : Seed) (xs : Words) :
    let f := resume v e a c n d
    let g := next f xs k
    g.s.c = {c with pos := 9316, prior := 54} ∧
      (before f xs k).s.c.tape = xs ++ low k :: high k :: c.tape := ⟨rfl,rfl⟩


def staged (v : View) (e : Words) (a : Layer) (c : Cursor) (n : Nat) (d : Seed)
    (t : Col) (k : Nat) :=
  let f := resume v e a c n d
  let w := before f (packet t f) k
  DenseOpening.start v e a w.s.c n

theorem complete (p : Physical ctx a) (dim : a.point.length = 24)
    (batch : answer (search ⟨a.seed,11⟩ concrete).value = some (n,d))
    (win : answer (search (work (resume v e a c n d)
      (packet (DenseMixing.mix (ctx.d 6) (gamma d)) (resume v e a c n d))) concrete).value =
        some (k,b)) :
    let f := resume v e a c n d
    let t := DenseMixing.mix (ctx.d 6) (gamma d)
    let u := staged v e a c n d t k
    DenseWhir.begin? v e 0 0 u = some (before f (packet t f) k) ∧
      Success t f k b := by
  refine ⟨inserted p dim batch _ _ _ _ _,?_⟩
  exact exact_fold (t := DenseMixing.mix (ctx.d 6) (gamma d)) (f := resume v e a c n d)
    dim (show 9296 < 2^32 by decide) (DenseOpening.valid v e a c n d)
    (DenseOpening.consistent p _ _ _ _ _) win

theorem emitted (jobs : Masks.Jobs) (top : Masks.TopOK v.tops = true)
    (len : (DenseCausal.lead v).length = 138)
    (ready : (DenseLaunch.gkr (jobs 6) v e concrete).value.status = .ready a)
    (batch : answer (search ⟨a.seed,11⟩ concrete).value = some (n,d))
    (win : answer (search (work (resume v e a blank n d)
      (packet (DenseMixing.mix (jobs 6) (gamma d)) (resume v e a blank n d))) concrete).value =
        some (k,b)) :
    let generated := DenseProposal.produce (jobs 6) v e concrete
    let pre := (DenseLaunch.gkr (jobs 6) v e concrete).value.sent
    let f := resume v e a blank n d
    let t := DenseMixing.mix (jobs 6) (gamma d)
    let u := staged v e a blank n d t k
    let g := next f (packet t f) k
    generated.value.words = pre ++ u.rest.tape ∧ generated.value.words.length = 9316 ∧
      DenseWhir.begin? v e 0 0 u = some (before f (packet t f) k) ∧
      Success t f k b ∧ g.s.c = {blank with pos := 9316,prior := 54} := by
  have h := DenseLaunch.through v e jobs concrete top len
  rw [DensePassage.Reaches,ready] at h
  obtain ⟨size,dim,p⟩ := h
  obtain ⟨start,folded⟩ := complete (v := v) (e := e) (c := blank) p dim batch win
  refine ⟨?_,?_,start,folded,rfl⟩
  · rw [DenseProposal.issued ready batch]
    simp only [DenseProposal.sent,win,DenseProposal.appendNonce,List.append_assoc,
      List.cons_append,List.nil_append]
    rfl
  · rw [DenseProposal.issued ready batch,DenseProposal.size _ _ size (DenseProposal.width _ _) _ _,
      win]
    rfl

#print axioms from_worker
#print axioms nonempty
#print axioms exact_fold
#print axioms inserted
#print axioms cursor
#print axioms complete
#print axioms emitted

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseConnection
