import NativeWorkAppDenseDrawPlan

/-!
Decode the private 17-word draw records. A row contains the absolute
worker offset, the key, and the full returned digest. Recompute every
digest before retaining its key. The count comes from the verifier.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawWire
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Observation)
open DenseDispatch (concrete)
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete

open DenseDrawOrder (Advances)
variable {n : Nat} {ws : Words} {ds : Advances}

def frame (a : Nat × Words) : Words :=
  BitVec.ofNat 32 a.1 :: (a.2 ++ List.ofFn (concrete a.2))

def read : Nat → Words → Option Advances
  | 0, [] => some []
  | 0, _::_ => none
  | _+1, [] => none
  | n+1, u::us => do
    let k := us.take 8
    guard (k.length == 8 && (us.drop 8).take 8 == List.ofFn (concrete k))
    let ds ← read n (us.drop 16)
    return (u.toNat,k) :: ds

def offsets (n : Nat) (rows : Words) :=
  (List.range n).map fun i => (rows[17*i]?.getD 0).toNat

def sized (a : Nat × Words) : Prop := a.1 < 2^32 ∧ a.2.length = 8
theorem decoded (ok : read n ws = some ds) :
    ds.length = n ∧ (∀ a ∈ ds, sized a) ∧ ws = ds.flatMap frame := by
  induction n generalizing ws ds with
  | zero =>
    cases ws <;> simp [read] at ok
    subst ds
    simp
  | succ n ih =>
    cases ws with
    | nil => simp [read] at ok
    | cons u us =>
      simp only [read,guard,Bind.bind,Option.bind_eq_some_iff,pure] at ok
      obtain ⟨_,test,ys,tail,r⟩ := ok
      split at test <;> try contradiction
      rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      cases r
      obtain ⟨len,good,eq⟩ := ih tail
      refine ⟨by rw [List.length_cons,len],?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | m
        · exact ⟨u.isLt,h.1⟩
        · exact good _ m
      · have size : BitVec.ofNat 32 u.toNat = u := by simp
        rw [List.flatMap_cons,frame,List.cons_append,List.append_assoc,← eq]
        simp only [size,← h.2]
        have back := List.take_append_drop 8 (us.drop 8)
        rw [List.drop_drop] at back
        rw [back,List.take_append_drop]

theorem framed (ok : read n ws = some ds) : ws.length = 17*n := by
  obtain ⟨rfl,good,rfl⟩ := decoded ok
  clear ok
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    have len := (good _ List.mem_cons_self).2
    simp only [List.flatMap_cons,List.length_append,frame,List.length_cons,List.length_ofFn,
      len,ih (fun _ h => good _ (List.mem_cons_of_mem _ h))]
    omega

theorem atIndex {i : Nat} {a : Nat × Words} (ok : read n ws = some ds)
    (ha : ds[i]? = some a) :
    ws[17*i]? = some (BitVec.ofNat 32 a.1) ∧
    (ws.drop (17*i+1)).take 8 = a.2 ∧
    (ws.drop (17*i+9)).take 8 = List.ofFn (concrete a.2) := by
  obtain ⟨rfl,good,rfl⟩ := decoded ok
  clear ok
  induction ds generalizing i with
  | nil => simp at ha
  | cons b ds ih =>
    rw [List.flatMap_cons]
    have len := (good _ List.mem_cons_self).2
    cases i with
    | zero =>
      cases Option.some.inj ha
      simp only [Nat.mul_zero,frame,List.cons_append,List.getElem?_cons_zero,
        List.append_assoc,List.drop_succ_cons,Nat.zero_add,true_and]
      have key : ∀ (zs : Words), (a.2 ++ zs).take 8 = a.2 := by
        intro zs; rw [← len,List.take_left]
      have drop : ∀ (zs : Words), (a.2 ++ zs).drop 8 = zs := by
        intro zs; rw [← len,List.drop_left]
      rw [List.drop_zero,key,drop]
      have first (us vs : Words) (e : us.length = 8) : (us ++ vs).take 8 = us := by
        rw [← e,List.take_left]
      exact ⟨rfl,first _ _ (by simp)⟩
    | succ i =>
      have l : (frame b).length = 17 := by simp [frame,len]
      have small : (frame b).length ≤ 17*i.succ := by omega
      rw [List.getElem?_cons_succ] at ha
      have prev := ih ha (fun _ h => good _ (List.mem_cons_of_mem _ h))
      have d (j : Nat) : (frame b ++ ds.flatMap frame).drop (17*i.succ+j) =
          (ds.flatMap frame).drop (17*i+j) := by
        rw [show 17*i.succ+j = (frame b).length+(17*i+j) by omega,← List.drop_drop,List.drop_left]
      rw [List.getElem?_append_right small,show 17*i.succ-(frame b).length = 17*i by omega,d 1,d 9]
      exact prev

theorem ticks (ok : read n ws = some ds) : offsets n ws = ds.map Prod.fst := by
  have len := (decoded ok).1
  apply List.ext_getElem
  · rw [offsets,List.length_map,List.length_range,List.length_map,len]
  intro i bound _
  have lt : i < ds.length := by simpa only [offsets,List.length_map,List.length_range,← len] using bound
  have atPos := (atIndex ok (List.getElem?_eq_getElem lt)).1
  have small := ((decoded ok).2.1 _ (List.getElem_mem lt)).1
  simp only [offsets,List.getElem_map,List.getElem_range,atPos,Option.getD_some,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]


variable {f : DenseWhir.Fold} {tape : Words}

def demand (f : DenseWhir.Fold) (tape ws : Words) : Option Advances := do
  let ds ← read 77 ws
  if ds.map Prod.snd == DenseDrawPlan.inputs tape concrete f.s.history.reverse then
    return ds
  else none

theorem accepted (ok : demand f tape ws = some ds) :
    read 77 ws = some ds ∧ ds.map Prod.snd = DenseDrawPlan.inputs tape concrete f.s.history.reverse := by
  simp only [demand,Bind.bind,Option.bind_eq_some_iff,pure] at ok
  obtain ⟨_,r,h⟩ := ok
  split at h <;> try contradiction
  rename_i eq
  cases h
  exact ⟨r,beq_iff_eq.mp eq⟩

theorem pair (ds : Advances) : (ds.map Prod.fst).zip (ds.map Prod.snd) = ds := by
  induction ds with
  | nil => rfl
  | cons a ds ih => simp only [List.map_cons,List.zip_cons_cons,Prod.mk.eta,ih]

theorem bound {ts : List Nat} (ok : demand f tape ws = some ds)
    (clk : offsets 77 ws = DenseDrawClock.expand ts) :
    ds = (DenseDrawClock.expand ts).zip (DenseDrawPlan.inputs tape concrete f.s.history.reverse) ∧
    ds.length = 77 ∧ ws = ds.flatMap frame := by
  obtain ⟨r,e⟩ := accepted ok
  refine ⟨?_,(decoded r).1,(decoded r).2.2⟩
  rw [← clk,ticks r,← e,pair]

#print axioms decoded
#print axioms framed
#print axioms atIndex
#print axioms ticks
#print axioms accepted
#print axioms pair
#print axioms bound

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseDrawWire
