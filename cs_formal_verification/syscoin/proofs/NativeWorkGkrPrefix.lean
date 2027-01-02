import NativeWorkGkrPorts

/-!
Separate earlier GKR port observations from the current response.
Positions in the journal are counted after classification, retaining
multiplicity. The correspondence to the external journal remains an input.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrChallenges
open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Event)
open ReleaseStream (Report)
open GkrOrigin (Site)
open StageBinding (config)
open TranscriptSteps (Action)
open GkrVisible (Port window narrow ports decode)
open GkrReads (calls Past)
open WorkView (Seen)
attribute [local irreducible] Blake.hashes TranscriptSteps.check GkrVisible.replay

variable {r : Report} {as : List Action} {ctx : Gkr.Generated.Context} {fin : Gkr.Segment}
  {x : Site r.tr.events 0} {body stop : List Event} {J : Type}

theorem decode_drop {ps : List Port} {cs : Past} (h : GkrVisible.decode ps = some cs) (n : Nat) :
    GkrVisible.decode (ps.drop n) = some (cs.drop n) := by
  induction n generalizing ps cs with
  | zero => simpa
  | succ n ih =>
    cases ps with
    | nil =>
      have e : [] = cs := Option.some.inj h
      subst cs
      rfl
    | cons p ps =>
      obtain ⟨k,_|v⟩ := p
      · contradiction
      rw [GkrVisible.decode,Option.map_eq_some_iff] at h
      obtain ⟨tail,ok,rfl⟩ := h
      exact ih ok

/-- Cut just before the selected occurrence, even if its key occurred
earlier. The physical log is newest-first, so the older part is a suffix. -/
theorem restrict_ports (src : GkrVisible.Source J) (k : Nat) (past later : Seen J)
    (i : Fin 24) (atCut : (ports src past).length = k + i.val) :
    ((window k (ports src (later ++ past))).reverse.take i.val).reverse =
      ((ports src past).reverse.drop k).reverse := by
  have eq : ports src (later ++ past) = ports src later ++ ports src past :=
    List.filterMap_append
  rw [window,eq,List.reverse_append,List.reverse_reverse,List.take_take,
    Nat.min_eq_left i.isLt.le,List.drop_append_of_le_length (by rw [List.length_reverse,atCut]; omega)]
  have len : ((ports src past).reverse.drop k).length = i.val := by
    rw [List.length_drop,List.length_reverse,atCut]; omega
  rw [List.take_left' len]

theorem Main.older_calls (h : Main r as x body stop fin) (j : Fin 4)
    (z : Slice r.a.stream r.tr.retained as ctx (config j) (offset j) (cursor j))
    (src : GkrVisible.Source J) (k : Nat) (past later : Seen J)
    (i : Fin 24) (atCut : (ports src past).length = k + i.val)
    (matched : GkrVisible.comparePorts
      (window k (ports src (later ++ past))) (visible as j) = true) :
    let cs := calls 24 z.input.seed (r.a.stream.drop (offset j))
    (ports src past).reverse.drop k = (cs.take i.val).map narrow ∧
      GkrVisible.decode ((ports src past).reverse.drop k).reverse =
        some (cs.take i.val).reverse := by
  dsimp only
  have cut := restrict_ports src k past later i atCut
  have all := h.collect j z src k (later ++ past) matched
  rw [GkrVisible.collect_eq] at all
  have good := decode_drop all (24-i.val)
  have size : (window k (ports src (later ++ past))).length = 24 := by
    rw [(GkrVisible.comparePorts_iff ..).mp matched,h.projection j z,List.length_map,
      List.length_reverse,GkrReads.count]
  have lemmaRev {α : Type} (xs : List α) (hx : xs.length = 24) :
      (xs.reverse.take i.val).reverse = xs.drop (24-i.val) := by
    rw [List.take_reverse,List.reverse_reverse,hx]
  constructor
  · rw [(GkrVisible.comparePorts_iff ..).mp matched,h.projection j z,List.map_reverse,
      List.reverse_reverse,← List.map_take] at cut
    exact (List.reverse_inj.mp cut).symm
  · rw [← cut,lemmaRev _ size,good]
    have hl := GkrReads.count 24 z.input.seed (r.a.stream.drop (offset j))
    rw [List.reverse_take,hl]

#print axioms Main.older_calls
#print axioms restrict_ports
#print axioms decode_drop
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GkrChallenges
end
