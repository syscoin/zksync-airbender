import NativeFinalPlan
import NativeReturn

/-!
SYSCOIN. A positive result of the modeled reader including the full image
guards passes the earlier reader at the same machine width. This transport
does not itself claim the machine counter cannot wrap. The existing bound
on normalized component callbacks still supplies that theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace RetainedEpilogue.FinalImage
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words Plan Walk Event)
open NC4.Sidecar.Cursor (readWire result result_run)
open NC4.Sidecar.Setup (Cache)
variable {A B : Type} {t : Cache} {g : ComponentChecks A B}
  {c : Checks} {digest : Words → Digest} {out : Receipt} {r n : Nat}
  {wire carrier value : NC4.Wire.Bytes} {hash : Keccak}
  {count : Nat → Nat} {bad : Word → Word} {p : Plan Receipt}

private theorem read_spec :
    readWire count t bad p wire = some out ↔
    ¬(wire.length < 9 ∨ NC4.Wire.limit < wire.length) ∧
    wire.take 4 = NC4.Wire.header ∧
    ∃ ws, ∃ tr : NC4.Sidecar.Receipt Receipt, NC4.Sparse.ManyPilot.decode (wire.drop 4) = some ws ∧
      Walk t p tr.events out ∧ tr.answer = out ∧ tr.rest = [] ∧
      ws = tr.retained ∧ count tr.expanded ≤ NC4.Sidecar.maxWords := by
  unfold readWire
  split
  · rename_i h
    simp only [h,not_true_eq_false,false_and,reduceCtorEq]
  rename_i len
  split
  · rename_i h
    simp only [h,and_false,false_and,reduceCtorEq]
  rename_i good
  simp only [len,not_false_eq_true,true_and,Decidable.not_not.mp good,
    Bind.bind,Option.bind_eq_some_iff,result_run]
  constructor
  · rintro ⟨ws,dec,pair,⟨tr,run,ok⟩,ret⟩
    split at ok
    · rename_i guard
      cases Option.some.inj ok
      cases Option.some.inj ret
      obtain ⟨walk,src⟩ := NC4.Sidecar.run_sound run
      rw [guard.1,List.append_nil] at src
      exact ⟨ws,tr,dec,walk,rfl,guard.1,src,guard.2⟩
    contradiction
  · rintro ⟨ws,tr,dec,walk,eq,rest,rfl,cap⟩
    subst out
    refine ⟨_,dec,_,⟨tr,?_,ite_eq_left ⟨rest,cap⟩⟩,rfl⟩
    exact (NC4.Sidecar.run_iff ..).mpr ⟨walk,by rw [rest,List.append_nil]; rfl⟩

/-- The suffix comes from the actual decoded input, including when a
machine counter function and a sticky error-word policy are supplied. -/
theorem read_iff (core : coreProfile out r n) :
    readWire count t bad (exactTerminal g c digest) wire = some out ↔
    readWire count t bad (terminal g c digest) wire = some out ∧
      ∃ ws, NC4.Sparse.ManyPilot.decode (wire.drop 4) = some ws ∧ clean r (lastImage ws) := by
  rw [read_spec,read_spec]
  constructor
  · rintro ⟨len,head,ws,tr,dec,walk,eq,rest,rfl,cap⟩
    obtain ⟨normal,extra⟩ := (walk_iff core).mp walk
    exact ⟨⟨len,head,_,tr,dec,normal,eq,rest,rfl,cap⟩,_,dec,extra⟩
  · rintro ⟨⟨len,head,ws,tr,dec,walk,eq,rest,rfl,cap⟩,ws',dec',extra⟩
    cases Option.some.inj (dec.symm.trans dec')
    exact ⟨len,head,_,tr,dec,(walk_iff core).mpr ⟨walk,extra⟩,eq,rest,rfl,cap⟩

private theorem output_spec :
    ABI.output count t bad p wire = some value ↔
      ∃ answer rounds total, readWire count t bad p wire = some answer ∧
        coreProfile answer rounds total ∧ value = payload answer.digest answer.statement := by
  simp only [ABI.output,Bind.bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a,read,⟨⟨u,k,z,m⟩,total⟩,dec,final⟩
    dsimp only at final
    split at final
    · rename_i ok
      obtain ⟨rfl,pos,rfl,rfl⟩ := ok
      exact ⟨a,k,total,read,⟨pos,dec⟩,(Option.some.inj final).symm⟩
    contradiction
  · rintro ⟨a,k,total,read,⟨pos,dec⟩,rfl⟩
    exact ⟨a,read,_,dec,ite_eq_left ⟨rfl,pos,rfl,rfl⟩⟩

theorem output_to_normal
    (pass : ABI.output count t bad (exactTerminal g c digest) wire = some value) :
    ABI.output count t bad (terminal g c digest) wire = some value := by
  obtain ⟨a,k,total,read,core,eq⟩ := output_spec.mp pass
  exact output_spec.mpr ⟨a,k,total,((read_iff core).mp read).1,core,eq⟩

theorem accepts_to_normal
    (ok : ABI.accepts count hash bad t (exactTerminal g c digest) wire carrier = true) :
    ABI.accepts count hash bad t (terminal g c digest) wire carrier = true := by
  unfold ABI.accepts at ok ⊢
  split at ok
  · contradiction
  rename_i h
  rw [ite_eq_right h]
  cases e : ABI.output count t bad (exactTerminal g c digest) wire with
  | none => rw [e] at ok; contradiction
  | some value => rw [e] at ok; rw [output_to_normal e]; exact ok


variable {v : Counted.Iterations A B} {bits : Nat}

/-- No fresh arithmetic estimate. Transfer the existing machine-width
bound only across runs that pass the very same output guard. -/
theorem output_eq (platform : 32 ≤ bits) (limit : ABI.LocalBounds t v) :
    ABI.output (· % (2^bits)) t bad (exactTerminal (Counted.components v) c digest) wire =
    ABI.output id t bad (exactTerminal (Counted.components v) c digest) wire := by
  apply Option.ext
  intro bs
  rw [output_spec,output_spec]
  constructor
  · rintro ⟨a,k,total,read,core,eq⟩
    rw [read_iff core,ABI.machine_wire bits platform bad limit] at read
    exact ⟨a,k,total,(read_iff core).mpr read,core,eq⟩
  · rintro ⟨a,k,total,read,core,eq⟩
    refine ⟨a,k,total,?_,core,eq⟩
    rw [read_iff core,ABI.machine_wire bits platform bad limit]
    exact (read_iff core).mp read

theorem machine_checked (platform : 32 ≤ bits) (limit : ABI.LocalBounds t v) :
    ABI.accepts (· % (2^bits)) hash bad t (exactTerminal (Counted.components v) c digest)
      wire carrier = true ↔
    ∃ tr, checked t (exactTerminal (Counted.components v) c digest) hash wire carrier tr := by
  rw [← Entry.accept_iff,← ABI.accepts_exact hash bad]
  unfold ABI.accepts
  rw [output_eq platform limit]

#print axioms read_iff
#print axioms output_to_normal
#print axioms accepts_to_normal
#print axioms output_eq
#print axioms machine_checked
end RetainedEpilogue.FinalImage
