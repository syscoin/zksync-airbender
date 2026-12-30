import NativeWorkHashComparison

/-!
FF09. Exact joint-oracle calculation for the one-block work interface.
The primitive here is a uniformly sampled compression function. The
public oracle sees the same primitive table as the work queries.
This is a finite distribution identity. It supplies no efficient
sampler of an exponential table, multi-block simulation, or fixed-hash
assumption.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open Finset RetainedEpilogue.Unified NativeSampler.DrawLayout
open scoped Classical
attribute [local irreducible] Fintype.card

/-- A primitive address contains a chaining value, 16 words, a byte
counter and the final bit. FF09 uses the low counter word here. -/
abbrev Address := Digest × (Fin 16 → Word) × Word × Bool
abbrev Work := Paired.Key 0
abbrev Primitive := Address → Digest

def initial := Blake.iv.setIfInBounds 0 (0x6A09E667 ^^^ 0x01010000 ^^^ 32)
def seed : Digest := fun i =>
  Statement.encode ((initial[i.val]?.getD 0).toBitVec)

theorem size (k : Work) : (Paired.unpack k).length ≤ 10 := by
  rw [Paired.unpack,List.length_ofFn]
  exact Nat.le_of_lt_succ k.1.isLt

def pad (xs : List Word) : Fin 16 → Word :=
  fun i => xs[i.val]?.getD ⟨0,by decide⟩

def addr (k : Work) : Address :=
  let xs := Paired.unpack k
  (seed,pad xs,⟨4 * xs.length,by
    have le : xs.length ≤ 10 := size k
    change 4 * xs.length < 4294967296
    omega⟩,true)

def active (a : Address) := (List.ofFn a.2.1).take (a.2.2.1.val / 4)

theorem readback (k : Work) : active (addr k) = Paired.unpack k := by
  have le := size k
  change (List.ofFn (pad (Paired.unpack k))).take
    (4 * (Paired.unpack k).length / 4) = Paired.unpack k
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  apply List.ext_getElem
  · simp only [List.length_take,List.length_ofFn]
    omega
  · intro i _ hi
    rw [List.getElem_take,List.getElem_ofFn]
    simp only [pad,List.getElem?_eq_getElem hi,Option.getD_some]

theorem unpack_injective : Function.Injective (@Paired.unpack 0) := by
  rintro ⟨⟨n,hn⟩,x⟩ ⟨⟨m,hm⟩,y⟩ u
  change List.ofFn x = List.ofFn y at u
  have same : n = m := by simpa using congrArg List.length u
  subst m
  have h : x = y := List.ofFn_injective u
  subst y
  rfl

theorem injective : Function.Injective addr := by
  intro a b eq
  apply unpack_injective
  rw [← readback,← readback b,eq]

theorem work_inputs (s t : Digest) (n : Nonce) :
    (addr (Paired.root 0 s n)).2.2 = ((⟨40,by decide⟩ : Word),true) ∧
    (addr (Paired.link 0 t)).2.2 = ((⟨32,by decide⟩ : Word),true) ∧
    addr (Paired.root 0 s n) ≠ addr (Paired.link 0 t) := by
  have r : (addr (Paired.root 0 s n)).2.2 = ((⟨40,by decide⟩ : Word),true) := by
    apply Prod.ext _ rfl
    apply Fin.ext
    change 4 * (Paired.unpack (Paired.root 0 s n)).length = 40
    rw [Paired.root,Paired.recover,(input_lengths s t n).1]
  have l : (addr (Paired.link 0 t)).2.2 = ((⟨32,by decide⟩ : Word),true) := by
    apply Prod.ext _ rfl
    apply Fin.ext
    change 4 * (Paired.unpack (Paired.link 0 t)).length = 32
    rw [Paired.link,Paired.recover,List.length_ofFn]
  refine ⟨r,l,fun h => ?_⟩
  have eq := congrArg (fun a : Address => a.2.2) h
  rw [r,l] at eq
  exact (by decide : ((⟨40,by decide⟩ : Word),true) ≠ ((⟨32,by decide⟩ : Word),true)) eq

/-- The executable hash on each work input actually runs one final
compression. Missing words read as zero inside Blake.compress. -/
def words (xs : List Word) : Array UInt32 :=
  ((xs.map Statement.asWord).map fun w => w.toNat.toUInt32).toArray

def finalBlock (a : Address) : Digest :=
  Statement.digest ⟨(Blake.compress initial (words (active a))
    a.2.2.1.val true).map UInt32.toBitVec⟩

theorem concrete (k : Work) : finalBlock (addr k) = pin 0 Statement.hash k := by
  rw [finalBlock,readback,pin,Statement.hash]
  have le := size k
  have len : (words (Paired.unpack k)).size = (Paired.unpack k).length := by simp [words]
  have one : max 1 (((words (Paired.unpack k)).size + 15)/16) = 1 := by omega
  have stop : min (16*(0+1)) (words (Paired.unpack k)).size = (Paired.unpack k).length := by omega
  simp only [Blake.hashes,Blake.absorb,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,Std.Legacy.Range.size,Nat.div_one,Nat.add_sub_cancel]
  unfold words at one stop
  rw [one]
  simp only [List.range'_succ,List.range'_zero,List.foldl_cons,List.foldl_nil,
    Id.run,Bind.bind,Pure.pure,stop]
  have ex : (words (Paired.unpack k)).extract 0 (Paired.unpack k).length =
      words (Paired.unpack k) := by
    rw [← len]
    apply Array.toList_inj.mp
    simp
  unfold words at ex
  rw [show 16*0 = 0 by rfl,ex]
  rfl

/-- Decode only an exact work address. Check IV, final bit, counter and
every padding lane by re-encoding. Other addresses share one persistent
independent table, including invalid encodings. -/
def decode (a : Address) : Option Work :=
  if h : (active a).length ≤ 10 then
    let k := Paired.key 0 (active a) h
    if addr k = a then some k else none
  else none

theorem valid (k : Work) : decode (addr k) = some k := by
  have h : (active (addr k)).length ≤ 10 := by rw [readback]; exact size k
  have eq : Paired.key 0 (active (addr k)) h = k := by
    apply unpack_injective
    exact (Paired.recover 0 (active (addr k)) h).trans (readback k)
  rw [decode,dite_eq_left h]
  simp only [eq,ite_true]

theorem decoded {a : Address} {k : Work} (h : decode a = some k) : addr k = a := by
  unfold decode at h
  split at h
  · dsimp only at h
    split at h
    · rename_i eq
      cases Option.some.inj h
      exact eq
    · contradiction
  · contradiction

abbrev Spare := {a : Address // decode a = none} → Digest
abbrev World := Table 0 × Spare

def parts (f : Primitive) : World := (f ∘ addr,fun a => f a.val)
private theorem present {a : Address} (h : decode a ≠ none) : (decode a).isSome := by
  cases e : decode a with
  | none => exact False.elim (h e)
  | some k => rfl

def simulate (w : World) (a : Address) : Digest :=
  if h : decode a = none then w.2 ⟨a,h⟩ else w.1 ((decode a).get (present h))

theorem in_range (w : World) (k : Work) : simulate w (addr k) = w.1 k := by
  simp [simulate,valid]

theorem join (f : Primitive) : simulate (parts f) = f := by
  funext a
  unfold simulate
  split
  · rfl
  · rename_i ne
    have is := present ne
    exact congrArg f (decoded (Option.some_get is).symm)

theorem split_table (w : World) : parts (simulate w) = w := by
  apply Prod.ext
  · exact funext (in_range w)
  · funext a
    change simulate w a.val = w.2 a
    rw [simulate,dite_eq_left a.property]

def splitOracle : Primitive ≃ World := ⟨parts,simulate,join,split_table⟩

/-- The query control can also be in superposition. Include both ports
in the same basis and leave arbitrary reference registers alone. -/
abbrev Port := Work ⊕ Address
abbrev Output := Fin 8 → BitVec 32
abbrev Basis (W : Type) := Port × Output × W

def real (f : Primitive) : Port → Digest := Sum.elim (f ∘ addr) f
def ideal (w : World) : Port → Digest := Sum.elim w.1 (simulate w)

def toggle {W : Type} (u : Port → Digest) (b : Basis W) : Basis W :=
  (b.1,fun i => b.2.1 i ^^^ Statement.asWord (u b.1 i),b.2.2)

theorem reversible {W : Type} (u : Port → Digest) :
    Function.Involutive (toggle (W := W) u) := by
  rintro ⟨a,y,z⟩
  simp only [toggle]
  have eq : (fun i => y i ^^^ Statement.asWord (u a i) ^^^ Statement.asWord (u a i)) = y := by
    funext i
    rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  rw [eq]

/-- Permuting amplitudes by an involution is the usual XOR query.
The scalar type is arbitrary, including complex amplitudes. -/
def query {W R : Type} (u : Port → Digest) (ψ : Basis W → R) : Basis W → R :=
  ψ ∘ toggle u

local instance responseFinite : Fintype (BitVec 32) :=
  Fintype.ofEquiv (Fin (2^32)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩
local instance extras : Fintype {a : Address // decode a = none} := Fintype.ofFinite _

theorem norm_sum {W R B : Type} [Fintype W] [AddCommMonoid B]
    (u : Port → Digest) (ψ : Basis W → R) (weight : R → B) :
    (∑ b, weight (query u ψ b)) = ∑ b, weight (ψ b) :=
  Equiv.sum_comp (Equiv.mk (toggle u) (toggle u) (reversible u) (reversible u)) (weight ∘ ψ)

theorem coherent (f : Primitive) : ideal (splitOracle f) = real f := by
  change Sum.elim (f ∘ addr) (simulate (parts f)) = _
  rw [join]
  rfl

/-- Both the distribution of the query operator and every statistic of
an experiment given this operator are preserved. The experiment can
re-use it arbitrarily. There is no measurement of the address. -/
theorem equal_sums {W R B : Type} [AddCommMonoid B]
    (experiment : ((Basis W → R) → (Basis W → R)) → B) :
    (∑ f : Primitive, experiment (query (real f))) =
      ∑ w : World, experiment (query (ideal w)) := by
  apply Fintype.sum_equiv splitOracle
  intro f
  rw [coherent]

theorem equal_means {W R B : Type} [Field B] [CharZero B]
    (experiment : ((Basis W → R) → (Basis W → R)) → B) :
    (∑ f : Primitive, experiment (query (real f))) / (Fintype.card Primitive : B) =
      (∑ w : World, experiment (query (ideal w))) / (Fintype.card World : B) := by
  rw [equal_sums,Fintype.card_congr splitOracle]

/-- The ordinary work decision is a special case. This cancellation
does not give a quantum analogue of an ordered worker history. -/
theorem restricted (P : Table 0 → Prop) :
    (univ.filter fun f : Primitive => P (f ∘ addr)).card =
      (univ.filter P).card * Fintype.card Spare := by
  rw [← card_univ,← card_product]
  apply card_equiv splitOracle
  intro f
  simp only [mem_filter,mem_product,mem_univ,true_and,and_true]
  rfl

open WorkView NativeChain NativeReceiptBudget NativeReceiptBudget.Machine

theorem receipt {J K : Type} (s : Concrete.Scenario J K) (v : Release) (key : Boundary.Hash) :
    (univ.filter fun f : Primitive => Concrete.decision s v key
      (HashComparison.resultOf (f ∘ addr)
        (HashComparison.callerTree 0 s s.fuel []))).card =
      Concrete.idealCount s v key 0 * Fintype.card Spare := by
  simp only [HashComparison.caller_result]
  exact restricted (fun t => Concrete.decision s v key
    (play s.next (atHash s.req (Concrete.mode s) (Paired.tableHash t)) s.fuel []))

#print axioms size
#print axioms readback
#print axioms unpack_injective
#print axioms injective
#print axioms work_inputs
#print axioms concrete
#print axioms valid
#print axioms decoded
#print axioms in_range
#print axioms join
#print axioms split_table
#print axioms reversible
#print axioms norm_sum
#print axioms coherent
#print axioms equal_sums
#print axioms equal_means
#print axioms restricted
#print axioms receipt

end Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
end
