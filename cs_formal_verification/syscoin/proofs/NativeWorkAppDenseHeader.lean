import NativeWorkAppDenseLookup

/-!
The incoming standalone header fits the ordinary table exactly when the
domain allows 178 words. Recover the count with a table-derived header
as an average over all fixed incoming seeds on the very same population.
The remaining experiment uses keys of at most ten words. Nothing here
makes the seeded compression calls independent random functions.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHeader
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseDriver (Exposure Fits)
open DenseExposure (seen Same)
open DenseDomain (domain oracle)
open scoped Classical
open DenseLookup (Outcome couple header fromHeader)
open DenseJournal (Entry Call Checked)
open NativeSampler.DrawLayout (Digest)
open NativeSampler.DrawLayout.Paired (Key key recover)
open DenseDomain (address)
open Finset
noncomputable section
attribute [local irreducible] Blake.hashes Statement.hash Fintype.card domain seen
variable {e : Nat} {v : View} {extras : Words}

def addr (e : Nat) (xs : Words) (bound : xs.length ≤ e+10) : Key e :=
  key e (xs.map Statement.encode) (by simpa)

theorem decode (xs : Words) (bound : xs.length ≤ e+10) : address (addr e xs bound) = xs := by
  rw [address,addr,recover,List.map_map]
  exact List.map_id _

def freshSeed (d : Digest) : Seed := ⟨Array.ofFn (fun i => Statement.asWord (d i))⟩

theorem read (t : Blocks.Table e) (k : Key e) :
    (DenseJournal.read (address k) (oracle t)).value = freshSeed (t k) := by
  have a : oracle t (address k) = fun i => Statement.asWord (t k i) :=
    funext (DenseDomain.read t k)
  simp only [DenseJournal.read,freshSeed,a]

theorem small {n : Nat} {α : Type} {p : Call α} (ok : Checked n p) (H : Oracle) :
    ∀ c ∈ seen (p H).log, c.1.length ≤ n + 10 := by
  rintro ⟨xs,i⟩ m
  have a : (xs,i) ∈ domain n := ok.bound H m
  exact DenseDomain.mem_iff.mp a

theorem separate {α : Type} {p : Call α} (ok : Checked 0 p)
    (t : Blocks.Table e) (k : Key e) (wide : 10 < (address k).length) (d : Digest) :
    p (oracle (Function.update t k d)) = p (oracle t) := by
  apply (DenseJournal.agrees ok _ _).mpr
  rintro ⟨xs,i⟩ m
  have tiny : xs.length ≤ 10 := small ok (oracle t) (xs,i) m
  let j := addr e xs (by omega)
  have a : address j = xs := decode xs _
  have ne : j ≠ k := by
    intro eq
    rw [← eq,a] at wide
    omega
  rw [← a,DenseDomain.read,DenseDomain.read,Function.update_of_ne ne]

def exchange (k : Key e) : (Blocks.Table e × Digest) ≃ (Blocks.Table e × Digest) :=
  let swap := fun p : Blocks.Table e × Digest => (Function.update p.1 k p.2,p.1 k)
  have twice : Function.Involutive swap := by
    rintro ⟨t,d⟩
    simp only [swap,Function.update_self,Function.update_idem,Function.update_eq_self]
  ⟨swap,swap,twice,twice⟩

theorem average (k : Key e) (wide : 10 < (address k).length)
    (tape : Words) (test : Digest → DenseJournal.Entry Outcome → Prop) :
    Fintype.card Digest *
      (univ.filter fun t : Blocks.Table e =>
        test (t k) (couple (freshSeed (t k)) tape (oracle t))).card =
      ∑ d : Digest, (univ.filter fun t : Blocks.Table e =>
        test d (couple (freshSeed d) tape (oracle t))).card := by
  let f := fun p : Blocks.Table e × Digest =>
    if test (p.1 k) (couple (freshSeed (p.1 k)) tape (oracle p.1)) then 1 else 0
  have h := Equiv.sum_comp (exchange k) f
  have replace (t : Blocks.Table e) (d : Digest) :
      f (exchange k (t,d)) =
        if test d (couple (freshSeed d) tape (oracle t)) then 1 else 0 := by
    simp only [f,exchange,Equiv.coe_fn_mk,Function.update_self,
      separate (DenseLookup.paired 0 (freshSeed d) tape) t k wide d]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [replace] at h
  have same (t : Blocks.Table e) :
      (∑ d : Digest, f (t,d)) = Fintype.card Digest *
        (if test (t k) (couple (freshSeed (t k)) tape (oracle t)) then 1 else 0) := by
    let z : Nat := if test (t k) (couple (freshSeed (t k)) tape (oracle t)) then 1 else 0
    change (∑ _ : Digest, z) = Fintype.card Digest * z
    rw [sum_const,card_univ,smul_eq_mul]
  simp only [same,← mul_sum] at h
  simp only [card_filter]
  rw [sum_comm (s := (univ : Finset Digest))]
  exact h.symm

theorem header_count (ok : (header v extras).length = 178) (room : 168 ≤ e)
    (tape : Words) (keep : Outcome → Prop) :
    Fintype.card Digest *
      (univ.filter fun t : Blocks.Table e => keep (fromHeader v extras tape (oracle t)).value).card =
      ∑ d : Digest, (univ.filter fun t : Blocks.Table e =>
        keep (couple (freshSeed d) tape (oracle t)).value).card := by
  let k := addr e (header v extras) (by omega)
  have a : address k = header v extras := decode _ _
  have wide : 10 < (address k).length := by rw [a,ok]; decide
  have step (t : Blocks.Table e) :
      (fromHeader v extras tape (oracle t)).value =
        (couple (freshSeed (t k)) tape (oracle t)).value := by
    simp only [fromHeader,DenseJournal.nextCall,← a,read]
  simp only [step]
  exact average k wide tape (fun _ out => keep out.value)


theorem extra {α : Type} (p : Seed → Call α) (tiny : ∀ s, Checked 0 (p s))
    (k : Words) (wide : 10 < k.length) (H : Oracle) :
    (seen (DenseJournal.nextCall (DenseJournal.read k) p H).log).card =
      8 + (seen (p (DenseJournal.read k H).value H).log).card := by
  let r := p (DenseJournal.read k H).value H
  change (seen (.full k (H k) :: r.log)).card = 8 + (seen r.log).card
  rw [DenseExposure.cons,card_union_of_disjoint]
  · have inj : Function.Injective (fun i : Fin 8 => (k,i)) := fun _ _ eq => (Prod.mk.inj eq).2
    rw [DenseExposure.slots,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · apply disjoint_left.mpr
    intro c hc h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    have bound : k.length ≤ 10 := small (tiny _) H (k,i) h
    omega

theorem all_tables (ok : (header v extras).length = 178) (room : 168 ≤ e)
    (tape : Words) (H : Oracle) :
    let p := fromHeader v extras tape
    let n := (seen (couple (DenseJournal.read (header v extras) H).value tape H).log).card
    (DenseJournal.tables e p H).card * (2^32)^(8+n) = Fintype.card (Blocks.Table e) ∧
      (∑ a ∈ DenseJournal.paths e p, DenseJournal.weight e a) = Fintype.card (Blocks.Table e) := by
  have cert := DenseLookup.with_header (e := e) v extras tape (by omega)
  have add : (seen (fromHeader v extras tape H).log).card = _ :=
    extra (fun s => couple s tape) (fun _ => DenseLookup.paired ..)
      (header v extras) (by omega) H
  have eq := DenseJournal.mass cert H
  rw [add] at eq
  exact ⟨eq,DenseJournal.conservation cert⟩

#print axioms decode
#print axioms read
#print axioms small
#print axioms separate
#print axioms average
#print axioms header_count
#print axioms extra
#print axioms all_tables

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseHeader
