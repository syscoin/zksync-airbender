import NativeWorkAppDenseCubic

/-!
Generate each coefficient buffer before its custom-IV compression.
The result retains the exact prior messages on either stopping branch.
Only the caller may append the four terminal children and request a split.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSteps
open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
open Host.Tower (model_mul)
open Reduction (model_add model_one model_zero)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash
open DenseChildren (Quad plug pack Holds)
open DenseCubic (Halt guardAt msg Ts)
open DenseMoments (collect leaf)
local notation "dec6" => Host.Tower.decode

inductive Exit where
  | stopped (why : Halt)
  | done (children : Quad)

structure Report where
  seed : Seed
  req : Request
  draws : List Elem
  sent : Words
  result : Exit

def Report.prepend (a : Report) (w : Words) (x : Elem) : Report :=
  {a with draws := x::a.draws, sent := w ++ a.sent}

def generate (h : Hashes) (b : Elem) :
    List Elem → Seed → Request → DenseChildren.Table → Report
  | [],s,q,t => ⟨s,q,[],[],.done (t [])⟩
  | p::ps,s,q,t =>
    match guardAt q p with
    | some why => ⟨s,q,[],[],.stopped why⟩
    | none =>
      let w := msg p (collect (leaf t b) ps)
      let u := Gkr.step h s p w
      (generate h b ps u.1 u.2.2 (plug t u.2.1)).prepend w u.2.1

def Report.atSplit (r : Report) : DenseGkr.End :=
  ⟨r.seed,r.req,r.draws,⟨0,[],[],0,[],[]⟩⟩

/-- All emitted buffers pass the raw request check at their original
seed. A failed round has no coefficient packet and consumes no draw. -/
inductive Trace (h : Hashes) (b : Elem) : List Elem → Seed → Request → Report → Prop
  | done (s q v) (last : DenseGkr.pairEnd b q (pack v) = true) :
      Trace h b [] s q ⟨s,q,[],[],.done v⟩
  | stopped (s q p ps why) (atStop : guardAt q p = some why) :
      Trace h b (p::ps) s q ⟨s,q,[],[],.stopped why⟩
  | step (s q p ps w a) (go : guardAt q p = none)
      (size : w.length = 24) (ok : roundOK q w = true)
      (next : Trace h b ps (Gkr.step h s p w).1 (Gkr.step h s p w).2.2 a) :
      Trace h b (p::ps) s q (a.prepend w (Gkr.step h s p w).2.1)

variable {h : Hashes} {b : Elem} {s : Seed} {q : Request} {ps : List Elem} {a : Report}

theorem extent (tr : Trace h b ps s q a) :
    a.sent.length = 24 * a.draws.length ∧
    match a.result with
    | .done _ => a.draws.length = ps.length
    | .stopped _ => a.draws.length < ps.length := by
  induction tr with
  | done => simp
  | stopped => simp
  | step s q p ps w a _ len _ _ ih =>
    simp only [Report.prepend,List.length_append,len,List.length_cons]
    refine ⟨by omega,?_⟩
    have h' := ih.2
    cases e : a.result <;> rw [e] at h' <;> simp_all only [Nat.succ_lt_succ_iff]

noncomputable section
variable {f g : Nat → L} {k : Nat} {z : List L} {t : DenseChildren.Table}

theorem terminal (ok : Holds t f g k z)
    (correct : Local.correct (Ts f g k b) z [] q) (hc : Host.good q.claim) :
    DenseGkr.pairEnd b q (pack (t [])) = true := by
  let w := pack (t [])
  let rhsFn := fun u : DenseGkr.Four => (u.1.1*u.1.2 + u.2.1*u.2.2*dec6 b) * dec6 q.weight
  apply (DenseCubic.eq_iff (Ext.mul_valid _ _) hc).mpr
  refine Eq.trans (b := rhsFn (DenseGkr.received w)) ?_ ?_
  · simp only [w,rhsFn,DenseGkr.received,Ext.horner,List.foldr_cons,List.foldr_nil,
      model_mul,model_add,model_zero,zero_mul,add_zero]
  · rw [DenseChildren.recover,DenseChildren.at_end ok,correct]
    simp only [rhsFn,DenseGkr.expected,DenseGkr.interpolate,Ts,DenseGkr.terms,List.map_nil,
      NativeSampler.Layer.weighted,Local.remainingFn,List.append_nil,
      NativeSampler.Layer.relation,one_mul,add_zero]
    ring

def Exact (f g : Nat → L) (k : Nat) (z : List L) (r : Report) : Prop :=
  ∀ v, r.result = .done v → DenseGkr.received (pack v) =
    DenseGkr.expected f g k (z ++ r.draws.map dec6)

theorem generated (h : Hashes) (s : Seed) (ok : Holds t f g k z)
    (correct : Local.correct (Ts f g k b) z ps q) (hc : Host.good q.claim) :
    let r := generate h b ps s q t
    Trace h b ps s q r ∧ Exact f g k z r := by
  induction ps generalizing t z q s with
  | nil =>
    rw [generate]
    refine ⟨.done _ _ _ (terminal ok correct hc),?_⟩
    intro v ev
    cases ev
    simpa only [DenseChildren.recover,List.map_nil,List.append_nil] using DenseChildren.at_end ok
  | cons p ps ih =>
    rw [generate]
    cases e : guardAt q p with
    | some why => exact ⟨.stopped _ _ _ _ _ e,fun _ he => by cases he⟩
    | none =>
      let w := msg p (collect (leaf t b) ps)
      let u := Gkr.step h s p w
      obtain ⟨tr,exactChildren⟩ := ih u.1 (DenseChildren.fold ok u.2.1)
        (DenseCubic.advance h s ok b p ps) (Ext.horner_valid _ _)
      refine ⟨.step _ _ _ _ w _ e (DenseChildren.width _) (DenseCubic.accept ok correct hc) tr,?_⟩
      intro v ev
      simpa only [Report.prepend,List.map_cons,List.append_assoc,List.singleton_append,u,w] using exactChildren v ev

theorem split (ok : Exact f g k [] a) {v : Quad} (ev : a.result = .done v) (h : Hashes) :
    DenseProduct.RightAt f g k (DenseGkr.splitPair h a.atSplit (pack v)) := by
  apply (DenseProduct.next_iff h a.atSplit (pack v) f g k).mpr
  rw [DenseGkr.split_value,ok v ev,List.nil_append]
  rfl

#print axioms extent
#print axioms terminal
#print axioms generated
#print axioms split

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSteps
