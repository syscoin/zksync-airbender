import NativeWorkGkrReads
import NativeWorkWhirDraws
import NativeWorkArchiveReader

/-! Join the original NC4 recovery and verifier observations at the
GKR / WHIR boundary. The retained stream and the expanded proof have
different offsets. Both readers use one report and the same log. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.TranscriptRead
open WhirLocal RetainedEpilogue.Unified
open V33.Guest (Buf)
open ReleaseStream (Files Report)
open GkrOrigin (Site)
open GkrReads (ordered point)
attribute [local irreducible] Blake.hashes Statement.hash ReleaseStream.check
  GkrReads.Archive.read Draws.inspect

def run (release : Bool) (wire : Buf) (files : Files) (bs : Buf) :
    Option (Report × Draws.WordsRead) := do
  let r ← GkrReads.Archive.read wire files bs
  guard (!release || ReleaseStream.registered r)
  let d ← Draws.inspect r.tr.retained bs
  return (r,d)

variable {release : Bool} {wire bs : Buf} {files : Files}
  {r : Report} {d : Draws.WordsRead}

theorem accepted (ok : run release wire files bs = some (r,d)) :
    GkrReads.Archive.read wire files bs = some r ∧
    (release = true → ReleaseStream.registered r = true) ∧
    Draws.inspect r.tr.retained bs = some d := by
  unfold run at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,h,b,g,q,w,p⟩ := ok
  change some (a,q) = some (r,d) at p
  cases Option.some.inj p
  refine ⟨h,?_,w⟩
  intro prod
  by_contra bad
  simp [prod,bad,guard] at g

theorem registered (ok : run true wire files bs = some (r,d)) :
    ReleaseStream.release wire files = some r := by
  obtain ⟨a,p,_⟩ := accepted ok
  exact Option.filter_eq_some_iff.mpr ⟨(GkrReads.Archive.feed_checked a).1,p rfl⟩

/-- The ordered 24 GKR coordinates and all first-shift opening positions
come from the same expanded and retained proof. Commitment realization,
the caller's stopped log and later rounds remain external. -/
theorem coupled (ok : run release wire files bs = some (r,d)) :
    ReleaseStream.check wire files = some r ∧ GkrReads.localCheck wire r bs = true ∧
    (∃ x : Site r.tr.events 0, GkrReads.recover bs r.a.stream = some (ordered x) ∧
      (ordered x).length = 24 ∧ (ordered x).map (fun c => point c.2) = x.cut.post.point) ∧
    ∃ a c, Openings.Located r.tr.retained 271 a ∧ Draws.Verified c bs a.o a.x ∧
      d = Draws.read c bs ∧ Draws.Positions r.tr.retained a d ∧
      (a.x.querySeed Blake.hashes a.o 0).toNat ≤ 8191 ∧
      (Whir.setupRound a.o a.x).delta = Ext.get ((d.delta.take 6).map reduceRaw) 0 := by
  obtain ⟨a,_,h⟩ := accepted ok
  obtain ⟨report,matchWire,x,rows,n,coords,_⟩ := GkrReads.Archive.feed_checked a
  obtain ⟨z,c,site,v,reads,pos,_,work,delta⟩ := Draws.fromFiles report h
  exact ⟨report,matchWire,⟨x,rows,n,coords⟩,z,c,site,v,reads,pos,work,delta⟩

#print axioms accepted
#print axioms registered
#print axioms coupled
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.TranscriptRead
