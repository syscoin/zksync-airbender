import NativeWorkAppDenseJournal
import NativeWorkAppDenseAbsorbs

/-!
Ordinary continuation reads inside a seeded GKR transcript.
Keep the custom chaining value as the compression initial state and
recompute each seeded call from its actual input. Only ordinary hashes
are varied on the finite table. This is a deterministic experiment.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCascade
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseDriver (Exposure Fits)
open DenseExposure (seen Same)
open DenseDomain (domain oracle)
open scoped Classical
open DenseJournal (Call Entry nextCall Checked)
open DenseAbsorbs (Op Frame Step)
variable {e : Nat}

def hashes (H : Oracle) : Hashes :=
  ⟨fun k => (DenseJournal.read k H).value, Blake.hashes.chain⟩

theorem lanes (H : Oracle) (k : Words) : ((hashes H).hash k).get = H k := by
  funext i
  change (Array.ofFn (H k))[i.val]?.getD 0 = H k i
  rw [Array.getElem?_eq_getElem (by simp),Array.getElem_ofFn,Option.getD_some]

private theorem cv_size (h m : Array UInt32) (n : Nat) (last : Bool) :
    (Blake.compress h m n last).size = 8 := by
  cases last <;> simp only [Blake.compress,Id.run,Bind.bind,Pure.pure,Array.size_ofFn,
    Bool.false_eq_true,↓reduceIte]

private theorem preserve (l : List Nat) (a : Array UInt32)
    (f : Array UInt32 → Nat → Array UInt32)
    (start : a.size = 8) (step : ∀ s j, (f s j).size = 8) :
    (l.foldl f a).size = 8 := by
  induction l generalizing a with
  | nil => exact start
  | cons j js ih => exact ih _ (step a j)

theorem ordinary_size (ws : Words) : (Blake.hashes.hash ws).words.size = 8 := by
  simp only [Blake.hashes,Blake.absorb,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl]
  simp only [Id.run,Bind.bind,Pure.pure,Array.size_map]
  apply preserve
  · rfl
  · intros
    exact cv_size ..

attribute [local irreducible] Blake.hashes Statement.hash

theorem honest : hashes concrete = Blake.hashes := by
  have eq : (fun k => (DenseJournal.read k concrete).value) = Blake.hashes.hash := by
    funext k
    change Seed.mk (Array.ofFn (Blake.hashes.hash k).get) = _
    have arr : Array.ofFn (Blake.hashes.hash k).get = (Blake.hashes.hash k).words := by
      apply Array.ext
      · rw [Array.size_ofFn,ordinary_size]
      intro j _ hj
      rw [Array.getElem_ofFn,Seed.get,Array.getElem?_eq_getElem hj,Option.getD_some]
    rw [arr]
  rw [hashes,eq]

def draw (s : Seed) : Nat → Call (Words × Seed)
  | 0 => DenseJournal.fixed ([],s)
  | 1 => DenseJournal.fixed (List.ofFn s,s)
  | n+2 => nextCall (DenseJournal.read (List.ofFn s)) fun d =>
    nextCall (draw d (n+1)) fun z => DenseJournal.fixed (List.ofFn s ++ z.1,z.2)

theorem drawn (e : Nat) (s : Seed) (n : Nat) : Checked e (draw s n) := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => exact DenseJournal.constant ..
  | one => exact DenseJournal.constant ..
  | more n _ ih =>
    rw [draw]
    apply DenseJournal.compose (DenseJournal.ordinary (by simp))
    intro d
    exact DenseJournal.compose (ih d) (fun _ => DenseJournal.constant ..)

theorem drawn_value (s : Seed) (n : Nat) (H : Oracle) :
    (draw s n H).value = Gkr.draw (hashes H) s n ∧ (draw s n H).log.length = n-1 := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | one => exact ⟨rfl,rfl⟩
  | more n _ ih =>
    obtain ⟨a,b⟩ := ih ((hashes H).hash (List.ofFn s))
    simp only [hashes] at a b
    rw [draw,Gkr.draw]
    simp only [nextCall,DenseJournal.fixed,List.append_nil,Nat.succ_ne_zero,↓reduceIte,hashes,a]
    exact ⟨trivial,by simp [DenseJournal.read] at b ⊢; omega⟩


def absorb (s : Frame) (k : Op) : Call Step :=
  let xs := s.tape.take k.size
  let a := GkrDigestSteps.commit s.prior (s.seed.get,xs)
  let d := Blake.hashes.chain s.seed xs
  let act := if k.blocks = 0 then a ++ GkrDigestSteps.digest s.prior d.get else a
  nextCall (draw d k.blocks) fun z =>
    DenseJournal.fixed ⟨⟨z.2,s.tape.drop k.size,s.prior+k.blocks⟩,VerifierReads.raw k.blocks z.1,act⟩

theorem seeded (e : Nat) (s : Frame) (k : Op) : Checked e (absorb s k) :=
  by
    unfold absorb
    apply DenseJournal.compose (drawn ..)
    intro
    exact DenseJournal.constant ..

theorem seeded_value (s : Frame) (k : Op) (H : Oracle) :
    (absorb s k H).value = DenseAbsorbs.generate (hashes H) s k ∧
    (absorb s k H).log.length = k.blocks-1 := by
  obtain ⟨val,len⟩ := drawn_value (Blake.hashes.chain s.seed (s.tape.take k.size)) k.blocks H
  simp only [absorb,nextCall,DenseJournal.fixed,List.append_nil,val,len]
  exact ⟨rfl,trivial⟩

def program (s : Frame) : List Op → Call Step
  | [] => DenseJournal.fixed ⟨s,[],[]⟩
  | k::ks => nextCall (absorb s k) fun a =>
    nextCall (program a.result ks) fun b =>
      DenseJournal.fixed ⟨b.result,a.reads ++ b.reads,a.actions ++ b.actions⟩

theorem checked (e : Nat) (s : Frame) (ks : List Op) : Checked e (program s ks) := by
  induction ks generalizing s with
  | nil => exact DenseJournal.constant ..
  | cons k ks ih =>
    rw [program]
    exact DenseJournal.compose (seeded ..) (fun _ =>
      DenseJournal.compose (ih _) (fun _ => DenseJournal.constant ..))

theorem link (s : Frame) (ks : List Op) (H : Oracle) :
    (program s ks H).value = DenseAbsorbs.run (hashes H) s ks ∧
    (program s ks H).log.length = (ks.map fun k => k.blocks-1).sum := by
  induction ks generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨a,b⟩ := seeded_value s k H
    obtain ⟨c,d⟩ := ih (DenseAbsorbs.generate (hashes H) s k).result
    simp only [program,nextCall,DenseJournal.fixed,List.append_nil,a,b,c,d,List.length_append,
      List.map_cons,List.sum_cons,DenseAbsorbs.run,and_self]

theorem transcript (s : Frame) (H : Oracle) :
    let r := program s DenseAbsorbs.plan H
    r.value = DenseAbsorbs.run (hashes H) s DenseAbsorbs.plan ∧
    r.log.length = 23 ∧ r.value.result.prior = s.prior + 47 := by
  obtain ⟨a,b⟩ := link s DenseAbsorbs.plan H
  obtain ⟨_,_,_,blocks,more⟩ := DenseAbsorbs.sizes
  dsimp only
  rw [a,b,more,DenseAbsorbs.run_width,blocks]
  exact ⟨rfl,rfl,rfl⟩

#print axioms lanes
#print axioms ordinary_size
#print axioms honest
#print axioms drawn
#print axioms drawn_value
#print axioms seeded
#print axioms seeded_value
#print axioms checked
#print axioms link
#print axioms transcript

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseCascade
