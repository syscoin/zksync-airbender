import NativeWorkGuestSample
import NativeWorkGuestRun

/-! Count through the first instruction which leaves the PC stationary,
as in the unprofiled transpiler. A canonical return is required as well.
This diagnostic rejects any unread input, even if it could be ignored
by an ordinary verifier. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestCycles
open V33.Guest V33.Group4
open NC4.Sparse (wordsOf bytesOf)
open GuestRun (Code Machine view start outputOK)
attribute [local irreducible] GuestSample.check GuestRun.compile GuestRun.step
  V33.Group4.Guest.accepts GuestRun.outputOK

def scan (c : Code) : Nat → Nat → Machine → Option (Nat × Machine)
  | 0, _, _ => none
  | fuel+1, i, s =>
    match GuestRun.step c s with
    | none => none
    | some t => if t.pc = s.pc then some (i+1,t) else scan c fuel (i+1) t

inductive Stopped (c : Code) : Machine → Nat → Machine → Prop where
  | last {s t} (e : GuestRun.step c s = some t) (same : t.pc = s.pc) : Stopped c s 1 t
  | next {s t u n} (e : GuestRun.step c s = some t) (moved : t.pc ≠ s.pc)
      (tail : Stopped c t n u) : Stopped c s (n+1) u

variable {c : Code} {s t : Machine} {i j n fuel : Nat}

theorem scanned (ok : scan c fuel i s = some (j,t)) :
    i < j ∧ j ≤ i+fuel ∧ Stopped c s (j-i) t := by
  induction fuel generalizing i s with
  | zero => simp [scan] at ok
  | succ k ih =>
    rw [scan] at ok
    split at ok
    · contradiction
    · rename_i u e
      split at ok
      · rename_i same
        cases Option.some.inj ok
        exact ⟨by omega,by omega,by rw [show i+1-i=1 by omega]; exact .last e same⟩
      · rename_i moved
        obtain ⟨pos,le,h⟩ := ih ok
        exact ⟨by omega,by omega,by rw [show j-i=j-(i+1)+1 by omega]; exact .next e moved h⟩

theorem stopped_run (h : Stopped c s n t) : GuestRun.run c n s = some t := by
  induction h with
  | last e _ => rw [GuestRun.run,e]; rfl
  | next e _ _ ih => rw [GuestRun.run,e]; exact ih

theorem earlier {a b : Machine} (h : Stopped c s n t) (k : Nat) (lt : k+1 < n)
    (ran : GuestRun.run c k s = some a) (e : GuestRun.step c a = some b) : b.pc ≠ a.pc := by
  induction h generalizing k with
  | last => omega
  | next first moved _ ih =>
    cases k with
    | zero =>
      rw [GuestRun.run] at ran
      cases Option.some.inj ran
      cases Option.some.inj (e.symm.trans first)
      exact moved
    | succ k =>
      rw [GuestRun.run,first] at ran
      exact ih k (by omega) ran

def execute (c : Code) (text : ByteArray) (limit : Nat) (a : GuestSample.Input) :
    Option (Nat × GuestSample.Report) := do
  if Guest.accepts c.image text then
    let x ← GuestSample.check c.image a
    let ws ← wordsOf a.tape
    let (count,final) ← scan c limit 0 (start ws)
    if final.tape.isEmpty && outputOK c final a.host then some (count,x) else none
  else none

variable {text : ByteArray} {a : GuestSample.Input} {x : GuestSample.Report}

theorem verified (ok : execute c text fuel a = some (n,x)) :
    GuestSample.check c.image a = some x ∧ 0 < n ∧ n ≤ fuel ∧
    Boot.InputExecution c.image text n a.tape x.b ∧
    ∃ ws u, wordsOf a.tape = some ws ∧ Stopped c (start ws) n u ∧
      Exit.run n (Exit.boot c.image ws) = some (view c.image u) ∧
      Exit.fullOutput (view c.image u) x.b ∧ u.tape = [] := by
  unfold execute at ok
  split at ok
  · rename_i inv
    obtain ⟨y,fields,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ws,tape,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨m,u⟩,hit,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i yes
      cases Option.some.inj h
      obtain ⟨empty,out⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨pos,le,stop⟩ := scanned hit
      rw [Nat.zero_add] at le
      rw [Nat.sub_zero] at stop
      have ran : Exit.run n (Exit.boot c.image ws) = some (view c.image u) := by
        rw [← GuestRun.from_boot c,stopped_run stop]; rfl
      rw [← (GuestSample.exact_data fields).2.2.2.1] at out
      have done := GuestRun.output_iff.mp out
      exact ⟨fields,pos,le,⟨inv,ws,n,_,NC4.Sparse.bytes_words tape,le_rfl,ran,done⟩,
        ws,u,tape,stop,ran,done,List.isEmpty_iff.mp empty⟩
    · contradiction
  · contradiction

#print axioms scanned
#print axioms stopped_run
#print axioms earlier
#print axioms verified
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestCycles
