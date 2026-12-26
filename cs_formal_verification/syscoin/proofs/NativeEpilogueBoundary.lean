import NativeEpilogue
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace RetainedEpilogue
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words Event)
open NC4.Sidecar.Setup (Cache)
variable {A B : Type} {t : Cache}

/-- This relation records just the component walks and the memory check from
one named event list. It says nothing about the execution those walks purport
to prove. Projecting to a different local relation requires the explicit
verification obligation in fromChecked. -/
def observed (t : Cache) (g : ComponentChecks A B) (hash : Image → Digest)
    (digest : Words → Digest) (events : List Event) (j : Nat) : Checks :=
  ⟨hash, fun stage l ch statement =>
    ∃ s, Matched t g s ∧ events = s.events ∧ stage = .loop j ∧
      l = layer digest s.h s.b ∧ ch = some (child s.h) ∧ statement = (child s.h).statement⟩

/-- Extract a strict count descent and the image relations from the modeled
checked source, even if its components have no interpretation as executions.
Opening the child is a distinct remaining obligation. -/
theorem fromChecked {g : ComponentChecks A B} {c : Checks} {digest : Words → Digest}
    {wire carrier : NC4.Wire.Bytes} {keccak : Keccak} {rec : NC4.Sidecar.Receipt Receipt}
    (source : checked t (terminal g c digest) keccak wire carrier rec) :
    ∃ s r n k, Matched t g s ∧ rec.events = s.events ∧
      rec.retained = s.h ++ s.middle ++ s.last ∧
      coreProfile rec.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + unified s.h + s.b.toNat ∧ k < n ∧ n ≤ 4095 ∧
      rec.answer.statement = (child s.h).statement ∧
      c.hash (image s.xs) = (child s.h).digest ∧
      rec.answer.digest = c.hash (record (prev (r-1)) (image s.xs) (program digest s.h)) ∧
      (c.verified (.loop (r-1)) (layer digest s.h s.b) (some (child s.h)) (child s.h).statement →
       Link c rec.answer (child s.h) (prev (r-1)) (layer digest s.h s.b)
         (image s.xs) (unified s.h + s.b.toNat) n) := by
  obtain ⟨r,n,positive,decoded⟩ := source.2.1
  have core : coreProfile rec.answer r n := ⟨positive,decoded⟩
  obtain ⟨s,ok,events,eq,_,_,_,_,_,done⟩ := splitWire source.1
  let trace := observed t g c.hash digest rec.events (r-1)
  have localFacts : trace.verified (.loop (r-1)) (layer digest s.h s.b)
      (some (child s.h)) (child s.h).statement :=
    ⟨s,ok,events,rfl,rfl,rfl,rfl⟩
  have link := endLink (c := trace) ok.headOK ok.cap done core localFacts
  obtain ⟨k,kd,total,lt,cap⟩ := exactCount (s := s) (r := r) link
  exact ⟨s,r,n,k,ok,events,eq,core,kd,total,lt,cap,link.carried,link.got,link.sent,
    endLink ok.headOK ok.cap done core⟩

#print axioms fromChecked
end RetainedEpilogue
