import CountChild
import CountStore

/-!
SYSCOIN. From a checked terminal receipt to the actual packed word
in the child's output slot. The hypotheses concern entry, the code,
the unpacked inputs and a location in RAM. Reaching that entry and
returning from the surrounding function are separate obligations.
-/
set_option autoImplicit false
namespace V33.NativeRoute.Release
open NativeChain NativeChain.Boundary
open RetainedEpilogue
open RetainedEpilogue.Unified.Statement (CompleteSlice iterations)
open V33.Guest (Buf keccak)

theorem compiled_child_store {wire carrier : Buf} {tr : NC4.Sidecar.Receipt Receipt}
    (src : checked Settlement.cache plan keccak wire carrier tr) :
    ∃ (slice : CompleteSlice) (r n k : Nat),
      Matched Settlement.cache (Counted.components iterations) slice ∧
      NC1.decode (child slice.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      tr.events = slice.events ∧ tr.retained = slice.h ++ slice.middle ++ slice.last ∧
      coreProfile tr.answer r n ∧ n = k + unified slice.h + slice.b.toNat ∧
      k < n ∧ n ≤ 4095 ∧
      let p := childProgram (r-1)
      ∀ s, placed p s ⟨0,r-1,0,3⟩ k → p.storeLoaded s.rom = true →
        RV.ROM_END ≤ (p.destination s).toNat →
        ∃ u, RV.run (p.ops.length + 5) s = some u ∧ u.pc = p.stop + 20 ∧
          u.rom = s.rom ∧ u.input = s.input ∧
          (RV.read u.loadView (p.destination s) 4).toNat = (child slice.h).wire.word := by
  obtain ⟨sl,r,n,k,matched,prior,events,kept,core,total,lt,cap,finish⟩ := compiled_child src
  refine ⟨sl,r,n,k,matched,prior,events,kept,core,total,lt,cap,?_⟩
  intro p s place code ram
  obtain ⟨t,ok,value⟩ := Option.map_eq_some_iff.mp (finish s place)
  have stored := p.storeAfter place.1 place.2.1 code ok
  rw [ite_eq_left ram] at stored
  obtain ⟨u,done,pc,rom,input,_,read⟩ := stored
  exact ⟨u,done,pc,rom,input,by rw [read]; exact value⟩

#print axioms compiled_child_store
end V33.NativeRoute.Release
