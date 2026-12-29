import NativeWorkRecordedPackets

/-! Check the launch and both native reads against the same nonce. This
is a statement about the data passed to the checker. The association
of those inputs with a particular deployment is external. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.RecordedRun
open Events Blocks.Concrete Blocks.WorkView
open RetainedEpilogue.Unified
open HashRead
variable {J K : Type} (c : Config J) {base : Scenario J K}
  {l : ProbePacket.Launch} {width : Nat} {ns : List Nat} {ps : List ProbePacket.Packet}
  {bs : List NC4.Sparse.Byte} {xs : List Input} {a : Args} {d : Block} {read : Reading}

theorem bound_read (binding : Binding c base width)
    (slot : c.header.slot = a.src.slot)
    (seed : c.seed = Statement.digest a.src.seed)
    (below : a.nonce.toNat < NativeWorkSchedule.limit)
    (valid : a.Valid) (ok : Reading.Checked a read) :
    let k := c.header.key a.nonce.toNat
    NativeRead (base.req k) (mode base k) read.depth read.view := by
  obtain ⟨bound,root,index⟩ := binding.candidate _ below
  intro k
  have good : HashRead.Matches base ⟨k,a,read,false⟩ := by
    refine ⟨valid,ok,?_,?_⟩
    · change base.req (c.header.key a.nonce.toNat) = a.request
      refine Prod.ext ?_ (Fin.ext index)
      rw [root,seed,Args.request,valid.seed]
      rfl
    · change (base.test (c.header.key a.nonce.toNat)).slot = some a.src.slot
      unfold Header.bound at bound
      rw [← slot]
      cases e : c.header.slot with
      | lookup k => rw [e] at bound; exact bound
      | memory => rw [e] at bound; rw [bound.1]; rfl
  exact read_at_key good

theorem checked_final (binding : Binding c base width)
    (slot : c.header.slot = l.src.slot)
    (seed : c.seed = Statement.digest l.src.seed)
    (cores : c.cores = l.cores)
    (ok : accepts c l ns ps bs xs a.nonce.toNat = true)
    (below : a.nonce.toNat < NativeWorkSchedule.limit) (src : a.src = l.src)
    (args : ReadCheck.args a = true)
    (digest : ReadCheck.reading a (.verify d true) = true)
    (advance : ReadCheck.reading a read = true) (kind : read.depth = .full) :
    let t := Events.job c (scheduler xs) base
    let k := c.header.key a.nonce.toNat
    let u := (k,read.view) :: (k,Visible.word (d 0).toNat) :: feed c [] xs
    complete t u ∧ u = fixed t := by
  have valid := (ReadCheck.args_iff _).mp args
  have ver := (ReadCheck.reading_iff _ _).mp digest
  have ready := (ReadCheck.reading_iff _ _).mp advance
  rw [← src] at seed slot
  have vr := bound_read c binding slot seed below valid ver
  have fr := bound_read c binding slot seed below valid ready
  dsimp only at fr
  rw [kind] at fr
  have pass : c.pass (d 0).toNat = true := by
    have bit : bits c.header.slot = a.bits := by
      rw [slot,valid.width]
      cases a.src <;> rfl
    rw [Config.pass,bit]
    exact ver.2.symm
  rw [src] at seed slot
  exact checked_execution c binding slot seed cores ok pass vr fr

#print axioms bound_read
#print axioms checked_final
end Ledger.NativeAdaptiveOracle.WorkStops.CPU.Bridge.Worker.RecordedRun
