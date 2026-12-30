import NativeWorkAppDenseOccurrence

/-!
Transfer the bounded worker experiment to the original table indexed by
word lists with explicit length. An assignment specifies every word of
every key, including the cells the interpreter never reads. Separate
commands and jobs do not get separate copies of an answer.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDomain
open RetainedEpilogue.Unified
open Blocks.Concrete
open NC4.Sidecar (Word Words)
open NativeSampler.DrawLayout (Digest Nonce)
open NativeSampler.DrawLayout.Paired (Key tableHash unpack)
open DenseDispatch (Oracle)
open DenseExposure (Cell Value seen retained)
open DenseDriver (Controller drive)
open Finset
open scoped Classical
noncomputable section
attribute [local irreducible] Blake.hashes Statement.hash Fintype.card

variable {e : Nat}

def oracle (f : Blocks.Table e) : Oracle :=
  fun xs i => Statement.asWord (tableHash f (xs.map Statement.encode) i)

def address (k : Key e) := (unpack k).map Statement.asWord

theorem decode (k : Key e) : (address k).map Statement.encode = unpack k := by
  unfold address
  rw [List.map_map]
  exact List.map_id _

theorem width (k : Key e) : (address k).length = k.1.val := by
  simp [address,unpack]

theorem unique {k l : Key e} (eq : address k = address l) : k = l := by
  have len := congrArg List.length eq
  rw [width,width] at len
  have vals := congrArg (List.map Statement.encode) eq
  rw [decode,decode] at vals
  cases k with
  | mk a p =>
    cases l with
    | mk b q =>
      have ab : a = b := Fin.ext len
      subst b
      have pq : p = q := List.ofFn_injective vals
      cases pq
      rfl

theorem read (f : Blocks.Table e) (k : Key e) (i : Fin 8) :
    oracle f (address k) i = Statement.asWord (f k i) := by
  rw [oracle,decode,tableHash]
  have h : (unpack k).length ≤ e+10 := by rw [unpack,List.length_ofFn]; exact Nat.le_of_lt_succ k.1.isLt
  rw [dite_eq_left h]
  have same : NativeSampler.DrawLayout.Paired.key e (unpack k) h = k := by
    apply unique
    rw [address,NativeSampler.DrawLayout.Paired.recover]
    rfl
  rw [same]

def domain (e : Nat) : Finset Cell :=
  univ.image fun t : Key e × Fin 8 => (address t.1,t.2)

theorem inside (k : Key e) (i : Fin 8) : (address k,i) ∈ domain e :=
  mem_image.mpr ⟨(k,i),mem_univ _,rfl⟩

theorem mem_iff {xs : Words} {i : Fin 8} :
    (xs,i) ∈ domain e ↔ xs.length ≤ e+10 := by
  constructor
  · intro h
    obtain ⟨⟨k,j⟩,_,eq⟩ := mem_image.mp h
    have a : address k = xs := (Prod.mk.inj eq).1
    rw [← a,width]
    exact Nat.le_of_lt_succ k.1.isLt
  · intro h
    let k := NativeSampler.DrawLayout.Paired.key e (xs.map Statement.encode) (by simpa)
    have a : address k = xs := by
      rw [address,NativeSampler.DrawLayout.Paired.recover,List.map_map]
      exact List.map_id _
    exact a ▸ inside k i

abbrev Values (e : Nat) := (domain e) → Value

def encode (f : Blocks.Table e) : Values e :=
  fun p => (oracle f p.val.1 p.val.2).toFin

def restore (a : Values e) : Blocks.Table e :=
  fun k i => a ⟨(address k,i),inside k i⟩

theorem restore_encode (f : Blocks.Table e) : restore (encode f) = f := by
  funext k i
  simp only [restore,encode,read,Statement.asWord]

theorem encode_restore (a : Values e) : encode (restore a) = a := by
  funext p
  rcases p with ⟨c,h⟩
  obtain ⟨⟨k,i⟩,_,rfl⟩ := mem_image.mp h
  simp only [encode,read,Statement.asWord,BitVec.toFin_ofFin,restore]

theorem resample (f g : Blocks.Table e) :
    DenseExposure.replace (oracle f) (domain e) (encode g) = oracle g := by
  funext xs i
  simp only [DenseExposure.replace]
  split
  · simp only [encode,BitVec.ofFin_toFin]
  · rename_i h
    have skip : ¬(xs.map Statement.encode).length ≤ e+10 := by
      rw [List.length_map]
      exact mt mem_iff.mpr h
    rw [oracle,oracle,tableHash,tableHash,dite_eq_right skip,dite_eq_right skip]

def sameRun (f : Blocks.Table e) (ctl : Controller) (fuel : Nat) :=
  univ.filter fun g : Blocks.Table e => drive (oracle g) ctl fuel = drive (oracle f) ctl fuel

theorem resampled (f g : Blocks.Table e) (ctl : Controller) (fuel : Nat) :
    g ∈ sameRun f ctl fuel ↔ encode g ∈ retained (oracle f) (domain e) ctl fuel := by
  simp only [sameRun,retained,mem_filter,mem_univ,true_and,resample]

theorem mass (f : Blocks.Table e) (ctl : Controller) (fuel : Nat) :
    (sameRun f ctl fuel).card =
    (2^32)^((domain e \ seen (drive (oracle f) ctl fuel).reads).card) := by
  rw [← DenseExposure.mass]
  apply card_bij (fun g _ => encode g)
  · exact fun g h => (resampled f g ctl fuel).mp h
  · intro a _ b _ eq
    simpa only [restore_encode] using congrArg restore eq
  · intro a h
    have eq := encode_restore a
    refine ⟨restore a,(resampled _ _ _ _).mpr ?_,eq⟩
    rwa [eq]

theorem total (e : Nat) : Fintype.card (Blocks.Table e) = (2^32)^(domain e).card := by
  let b : Blocks.Table e ≃ Values e := ⟨encode,restore,restore_encode,encode_restore⟩
  rw [Fintype.card_congr b]
  simp only [Values,Fintype.card_fun,Fintype.card_coe,Value,Fintype.card_fin]

open DenseDriver (Exposure Node Cursor Choice Signal)
open DenseDispatch (Input Plan Command)

def RootsOnly (es : List Exposure) :=
  ∀ r ∈ es, (DenseDriver.partialKey r).length = 10

theorem work {s : Cursor} {c : Input} {p : DenseWorkers.Pool} {cmd : Command} {v : Plan}
    (h : DenseDispatch.dispatch c s.sid s.tick p cmd = some v) (H : Oracle) :
    RootsOnly ((DenseDriver.worker s c v).see H) := by
  cases cmd with
  | poll | publish | complete =>
    all_goals
      simp only [DenseDispatch.dispatch,Bind.bind,pure,Option.bind_eq_some_iff] at h
      first
      | obtain ⟨_,_,_,_,_,_,eq⟩ := h; cases eq
      | obtain ⟨_,_,_,_,eq⟩ := h; cases eq
      simp [RootsOnly,DenseDriver.worker,Node.see]
  | issue w =>
    obtain ⟨_,_,_,_,rfl⟩ := DenseDispatch.issue h
    simp [RootsOnly,DenseDriver.worker,DenseDispatch.reservation,Node.see,
      DenseDriver.partialKey,DenseDispatch.key]

theorem turn {s : Cursor} {cmd : Choice} {n : Node}
    (ok : DenseDriver.next s cmd = some n) (H : Oracle) : RootsOnly (n.see H) := by
  unfold DenseDriver.next at ok
  split at ok <;> try contradiction
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    simp [RootsOnly,Node.see]
  · obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact work h H
  · simp only [Bind.bind,pure,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,eq⟩ := ok
    cases eq
    simp [RootsOnly,Node.see]
  · cases ok
    simp [RootsOnly,Node.see,DenseDriver.partialKey,DenseDispatch.key]
  · cases ok
    simp [RootsOnly,Node.see]

theorem roots_only (H : Oracle) (ctl : Controller) (fuel : Nat) (s : Cursor) (h : List Signal) :
    RootsOnly (DenseDriver.run H ctl fuel s h).reads := by
  induction fuel generalizing s h with
  | zero => simp [DenseDriver.run,RootsOnly]
  | succ fuel ih =>
    rw [DenseDriver.run]
    split
    · simp [RootsOnly]
    split
    · simp [RootsOnly]
    split
    · simp [RootsOnly]
    · rename_i n ok
      intro r mem
      obtain a|b := List.mem_append.mp mem
      · exact turn ok H r a
      · exact ih _ _ r b

theorem bounded (H : Oracle) (ctl : Controller) (fuel : Nat)
    (c : Cell) (m : c ∈ seen (drive H ctl fuel).reads) : c.1.length = 10 := by
  obtain ⟨r,mem,hit⟩ := mem_biUnion.mp m
  have len := roots_only H ctl fuel DenseDriver.boot [] r (List.mem_toFinset.mp mem)
  cases r with
  | partialWord k w =>
    rw [DenseExposure.slots,mem_singleton] at hit
    subst c
    exact len
  | full k d =>
    obtain ⟨_,_,rfl⟩ := mem_image.mp hit
    exact len

theorem weight (f : Blocks.Table e) (ctl : Controller) (fuel : Nat) :
    (sameRun f ctl fuel).card * (2^32)^(seen (drive (oracle f) ctl fuel).reads).card =
      Fintype.card (Blocks.Table e) := by
  have sub : seen (drive (oracle f) ctl fuel).reads ⊆ domain e := by
    rintro ⟨k,i⟩ mem
    apply mem_iff.mpr
    have eq : k.length = 10 := bounded _ _ _ _ mem
    omega
  rw [mass,total,← pow_add,card_sdiff_add_card_eq_card sub]

def restrict (e : Nat) (H : Oracle) : Blocks.Table e :=
  fun k i => Statement.encode (H (address k) i)

theorem restrict_read (H : Oracle) {xs : Words} (len : xs.length ≤ e+10) :
    oracle (restrict e H) xs = H xs := by
  obtain ⟨⟨k,i⟩,_,hit⟩ := mem_image.mp ((mem_iff (i := 0)).mpr len)
  have eq : address k = xs := (Prod.mk.inj hit).1
  subst xs
  funext j
  rw [read]
  rfl

theorem same (e : Nat) (H : Oracle) (ctl : Controller) (fuel : Nat) :
    drive (oracle (restrict e H)) ctl fuel = drive H ctl fuel := by
  apply (DenseExposure.determined H _ ctl fuel).mpr
  intro c m
  rw [restrict_read H (show c.1.length ≤ e+10 by rw [bounded H ctl fuel c m]; omega)]

def matching (e : Nat) (H : Oracle) (ctl : Controller) (fuel : Nat) :=
  univ.filter fun f : Blocks.Table e => drive (oracle f) ctl fuel = drive H ctl fuel

theorem exact_count (e : Nat) (H : Oracle) (ctl : Controller) (fuel : Nat) :
    (matching e H ctl fuel).card * (2^32)^(seen (drive H ctl fuel).reads).card =
      Fintype.card (Blocks.Table e) := by
  have eq : matching e H ctl fuel = sameRun (restrict e H) ctl fuel := by
    unfold matching sameRun
    rw [same]
  have count := weight (restrict e H) ctl fuel
  rw [same] at count
  rwa [eq]

open CPU.Bridge.Sequence
open DenseWorkers (Job State)
open DenseDispatch (concrete input)
open DenseCharges (partialKeys)
open DenseControl (controls expose)

theorem captured {js : List Job} {u : State} {st ev bs : List NC4.Sparse.Byte}
    {r : ObservationWire.Stream} {f : DenseWhir.State} (e : Nat)
    (plan : DenseWorkers.inputs f st ev = some js)
    (ok : DenseWorkers.Segments js bs r u) (eof : ObservationWire.finish r = true)
    (finish : DenseWorkers.done u r.count = true) :
    ∃ os, ObservationWire.decode bs = some os ∧ (expose js os concrete).records = os ∧
    let words := (partialKeys (expose js os concrete).reads).card + (js.map DenseCharges.chosen).toFinset.card * 7
    words ≤ u.issued + 252 ∧
      (matching e concrete (controls (js.map input) os) os.length).card * (2^32)^words =
        Fintype.card (Blocks.Table e) := by
  obtain ⟨os,decode,steps,_⟩ := DenseWorkers.exact_stream ok eof finish
  obtain ⟨_,_,_,card,bound,_⟩ := DenseCharges.totals plan steps finish
  refine ⟨os,decode,(DenseControl.recovery plan steps finish).1,?_⟩
  dsimp only
  rw [← card]
  exact ⟨bound,exact_count e concrete _ _⟩

#print axioms decode
#print axioms width
#print axioms unique
#print axioms read
#print axioms inside
#print axioms mem_iff
#print axioms restore_encode
#print axioms encode_restore
#print axioms resample
#print axioms resampled
#print axioms mass
#print axioms total
#print axioms work
#print axioms turn
#print axioms roots_only
#print axioms bounded
#print axioms weight
#print axioms restrict_read
#print axioms same
#print axioms exact_count
#print axioms captured

end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDomain
