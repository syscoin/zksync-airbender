import NativeWorkAppDenseContinuation

/-!
Generate the contiguous verifier stream forward with one policy per
search. On return the caller restores the saved future reads, actions,
calls and tape. The resulting prefix is consumed in a single foldlM.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSequence
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseWhir (Fold)
open DenseGkr (Cursor)
open DenseContest (Policy)
open DenseProposal (packet)
open DenseVectors (Col)
open DenseBatch (gamma)
open DenseContinuation (Correct arrive attach relay winner push)
attribute [local irreducible] DenseContest.search DenseWhir.foldOne DenseContinuation.winner
attribute [local irreducible] DenseParabola.fold DenseParabola.message
local notation "dec6" => Host.Tower.decode
structure Output where
  front : Cursor
  last : Fold
  column : Col
  alphas : List Elem

def generate (f : Fold) (t : Col) : List Policy → Option Output
  | [] => some ⟨f.s.c,f,t,[]⟩
  | a::as => do
    let xs := packet t f
    let (n,b) ← winner f xs a
    let r := gamma b
    let y ← generate (arrive f xs n) (push t r) as
    return {y with front := (attach f xs n y.front).s.c, alphas := r::y.alphas}

def scan (n : Nat) (f : Fold) (rs : List Elem) :=
  (List.range n).foldlM (fun u _ => DenseWhir.foldOne 19 u) (f,rs)

theorem first (n : Nat) (f : Fold) (rs : List Elem) :
    scan (n+1) f rs =
      (DenseWhir.foldOne 19 (f,rs)).bind fun u => scan n u.1 u.2 := by
  simp only [scan,List.range_succ_eq_map,List.foldlM_cons,List.foldlM_map]
  rfl

theorem relay_attach (f : Fold) (xs : Words) (n : Nat) (c : Cursor) :
    relay f (attach f xs n c).s.c = attach f xs n c := rfl

variable {ps : List Policy} {f : Fold} {t : Col} {o : Output}

theorem accepted (ok : Correct t f) (room : ps.length ≤ f.z.length)
    (bound : f.s.c.pos+20*ps.length ≤ 2^32)
    (exec : generate f t ps = some o) (rs : List Elem) :
    scan ps.length (relay f o.front) rs = some (o.last,rs ++ o.alphas) ∧
      Correct o.column o.last := by
  induction ps generalizing t f o rs with
  | nil =>
    simp only [generate,Option.some.injEq] at exec
    subst o
    exact ⟨by rw [List.append_nil]; rfl,ok⟩
  | cons a ps ih =>
    simp only [generate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at exec
    obtain ⟨⟨n,b⟩,win,y,tail,rfl⟩ := exec
    let g := arrive f (packet t f) n
    have positive : 0 < f.z.length := by simp only [List.length_cons] at room; omega
    have more : ps.length ≤ g.z.length := by
      change ps.length ≤ f.z.tail.length
      rw [List.length_tail]
      simp only [List.length_cons] at room
      omega
    have next : g.s.c.pos+20*ps.length ≤ 2^32 := by
      change f.s.c.pos+18+2+20*ps.length ≤ 2^32
      simp only [List.length_cons] at bound
      omega
    have pos : f.s.c.pos < 2^32 := by simp only [List.length_cons] at bound; omega
    obtain ⟨read,valid⟩ :=
      ih (DenseContinuation.preserves (f := f) (t := t) positive win) more next tail (rs ++ [gamma b])
    refine ⟨?_,valid⟩
    simp only [List.length_cons,first,relay_attach,
      DenseContinuation.step ok positive pos win y.front rs,Option.bind_some]
    rw [read,List.append_assoc]
    rfl

theorem shape (exec : generate f t ps = some o) :
    o.front.tape.length = 20*ps.length + f.s.c.tape.length ∧
    o.last.s.c.tape = f.s.c.tape ∧ o.last.s.c.actions = f.s.c.actions ∧
    o.last.s.c.reads = f.s.c.reads ∧ o.last.s.c.calls = f.s.c.calls ∧
    o.last.s.c.pos = f.s.c.pos + 20*ps.length ∧
    o.last.s.c.prior = f.s.c.prior + 2*ps.length ∧
    o.last.z.length = f.z.length - ps.length ∧
    o.last.entries.length = f.entries.length ∧ o.last.cap = f.cap ∧
    o.alphas.length = ps.length ∧ o.column = o.alphas.foldl push t := by
  induction ps generalizing t f o with
  | nil =>
    simp only [generate,Option.some.injEq] at exec
    subst o
    simp
  | cons a ps ih =>
    simp only [generate,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at exec
    obtain ⟨⟨n,b⟩,_,y,tail,rfl⟩ := exec
    obtain ⟨tape,left,acts,reads,calls,pos,prior,arity,terms,cap,len,col⟩ := ih tail
    have width := DenseParabola.size t f (f.z.headD Ext.zero) f.z.tail
    have step : (packet t f).length = 18 := width
    simp only [arrive,DenseInsertion.advance,DenseInsertion.result,DenseInsertion.paid,
      DenseInsertion.absorbed,DenseQuadratic.transition,List.length_tail,List.length_map]
      at tape left acts reads calls pos prior arity terms cap
    refine ⟨?_,left,acts,reads,calls,?_,?_,?_,terms,cap,?_,?_⟩
    · change ((packet t f) ++ DenseDispatch.low n :: DenseDispatch.high n :: y.front.tape).length = _
      rw [List.length_append,step,List.length_cons,List.length_cons,List.length_cons,tape]
      omega
    · rw [pos,List.length_cons]; omega
    · rw [prior,List.length_cons]; omega
    · rw [arity,List.length_cons]; omega
    · simp [len]
    · exact col

#print axioms first
#print axioms relay_attach
#print axioms accepted
#print axioms shape

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSequence
