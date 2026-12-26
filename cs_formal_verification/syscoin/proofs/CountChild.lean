import CountFinish
import NativeCounter

/-!
SYSCOIN. The child of a checked terminal invocation is the bridge or
another unified invocation. Identify exactly the word a corresponding
machine window returns. Reaching its entry with these inputs is separate.
-/
set_option autoImplicit false
namespace V33.NativeRoute.Release
open NativeChain NativeChain.Boundary
open RetainedEpilogue
open RetainedEpilogue.Unified.Statement (CompleteSlice iterations)
open V33.Guest (Buf keccak)
open V33.Counter.Image (Program)

def childProgram (loops : Nat) : Program :=
  match loops with
  | 0 => .bridge
  | _+1 => .unified

def placed (p : Program) (s : RV.State) (w : NC1.Regs) (k : Nat) : Prop :=
  s.pc = p.start ∧ p.loaded s.rom = true ∧
  RV.aligned (s.getReg p.source) 4 ∧ RV.aligned (s.getReg 2) 4 ∧
  NC1.U32.view (p.registers s) = w ∧ (p.total s).toNat = k

theorem compiled_child {wire carrier : Buf} {tr : NC4.Sidecar.Receipt Receipt}
    (src : checked Settlement.cache plan keccak wire carrier tr) :
    ∃ (slice : CompleteSlice) (r n k : Nat),
      Matched Settlement.cache (Counted.components iterations) slice ∧
      NC1.decode (child slice.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      tr.events = slice.events ∧ tr.retained = slice.h ++ slice.middle ++ slice.last ∧
      coreProfile tr.answer r n ∧ n = k + unified slice.h + slice.b.toNat ∧
      k < n ∧ n ≤ 4095 ∧
      ∀ s, placed (childProgram (r-1)) s ⟨0,r-1,0,3⟩ k →
        (RV.run (childProgram (r-1)).ops.length s).map (fun t => (t.getReg 10).toNat) =
          some (child slice.h).wire.word := by
  obtain ⟨sl,r,n,k,matched,events,kept,core,prior,total,lt,cap,_⟩ :=
    Root.observedLink (FinalImage.to_checked src)
  refine ⟨sl,r,n,k,matched,prior,events,kept,core,total,lt,cap,?_⟩
  intro s atStart
  obtain ⟨pc,image,base,sp,regs,amount⟩ := atStart
  have within : k ≤ 4095 := Nat.le_trans lt.le cap
  have fit : (childProgram (r-1)).total s ≤ 4095 := by
    apply BitVec.le_def.mpr
    rw [amount]
    exact within
  rw [Program.placement _ pc image base sp fit,regs,amount,(NC1.finish_spec within).mpr prior]
  rfl

#print axioms compiled_child
end V33.NativeRoute.Release
