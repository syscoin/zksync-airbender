import NativeBlakeBudget
import NativeBlakeSetup
import NativeLaterBound

/-! SYSCOIN. Both proof readers are fixed. All remaining parameters
operate on values and cannot select new sidecar instructions. The six-
callback bound concerns only the outer decoded proof, not its children. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace RetainedEpilogue.Unified.Delegation.Complete
open NC4.Sidecar (Word Words Event Plan Walk stream run)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted

structure Values (A B : Type) where
  init : Words → A
  gates : Gates
  update : Nat → Bool → A → Initial → Gkr.Output → A
  initBlake : Words → A → Word → B
  blakeGates : Gates
  blakeUpdate : Nat → B → Initial → Gkr.Output → B
  memory : Words → A → Word → B → Word → Word → Bool

variable {A B : Type} {t : Cache} {v : Values A B}
    {sl : Slice (State A) B} {us : List (Call (State A))} {bs : List (Call B)}
    {trace : NC4.Sidecar.Receipt Receipt} {c : NativeChain.Checks} {digest : Words → Digest}
    {wire carrier : Bytes} {hash : Keccak}

def Values.delegation (v : Values A B) : Callback B := ⟨v.blakeGates,releaseSetup,v.blakeUpdate⟩

def join (v : Values A B) : Whir.Complete.Callbacks A B where
  init := v.init
  gates := v.gates
  update := v.update
  initBlake := v.initBlake
  blake hdr _ _ := callback v.delegation hdr
  memory := v.memory

def model (v : Values A B) := Whir.Complete.model (join v)

theorem refinement (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (hash : Keccak) (bs carrier : Bytes) :
    ABI.accepts (· % (2^bits)) hash bad t (terminal (components (model v)) c digest) bs carrier =
      Entry.accept hash t (terminal (components (model v)) c digest) bs carrier := by
  apply Whir.Complete.refinement (v:=join v) bits platform bad
  exact fun hdr _ _ => callback_within t v.delegation hdr

structure Meter (h : Words) (u b kept full : Nat) : Prop where
  suffixCount : 1 ≤ trailing h ∧ trailing h ≤ u
  decoded : 343 + 80936*u + 74948*b ≤ kept
  expanded : 343 + 83258*u + 77132*b ≤ full
  cap : full ≤ 524288
  total : u + b ≤ 6

theorem meter (ok : NC4.Wire.verify t (terminal (components (model v)) c digest) wire = some trace)
    (q : Partition t (model v) sl us bs) (ev : trace.events = sl.events) :
    Meter sl.h us.length bs.length trace.retained.length trace.full.length := by
  have cap : trace.full.length ≤ 524288 :=
    (NC4.Sidecar.recover (NC4.Sparse.ManyPilot.retained ok).2.1).2.2.2.2
  have expanded : trace.full.length = 343 + (words true us).length + (words true bs).length :=
    (q.totals ev true).2.1
  have decoded : trace.retained.length = 343 + (words false us).length + (words false bs).length :=
    (q.totals ev false).2.1
  obtain ⟨mu,ku⟩ := Whir.Complete.all_calls (v:=join v) q.machines
  obtain ⟨mb,kb⟩ := all_calls (v:=v.delegation) (hdr:=sl.h) q.blakes
  have pos := localCounts q.matched.headOK
  refine ⟨?_,by omega,by omega,cap,by omega⟩
  rw [q.machineCount]
  omega

theorem accepted_one (q : Partition t (model v) sl us bs) (ev : trace.events = sl.events)
    {left right : List (Call B)} {x : Call B} (pos : bs = left ++ x :: right) :
    x.index = left.length ∧
    (∀ enc, run t enc (callback v.delegation sl.h x.index x.before)
      ((trace.source enc).drop (271 + (words enc us).length + 1 + (words enc left).length)) =
        some ⟨x.after,x.events,words enc right ++ sl.last⟩) ∧
    (∃ front first later b o r,
      x.events = front ++ (first ++ later) ∧
      Preamble Blake.hashes sl.h b ∧ Readout front o ∧
      Walk t (reader v.delegation.gates sl.h) front (b.init,o) ∧
      Walk t (initial b.init o) first r ∧
      Walk t (Whir.Later.verify Whir.Later.blake o.point r) later () ∧
      b.init.setup = releaseSetup ∧ x.after = v.blakeUpdate x.index x.before b.init o) := by
  refine ⟨(q.blakeAt ev pos false).1,fun enc => (q.blakeAt ev pos enc).2,?_⟩
  subst bs
  exact decompose (v:=v.delegation) (hdr:=sl.h) (focus q.blakes).2.1

theorem accepted {bits : Nat} {bad : Word → Word} (platform : 32 ≤ bits)
    (ok : ABI.accepts (· % (2^bits)) hash bad t (terminal (components (model v)) c digest)
      wire carrier = true) :
    ∃ tr s us bs r n k,
      checked t (terminal (components (model v)) c digest) hash wire carrier tr ∧
      Partition t (model v) s us bs ∧ tr.events = s.events ∧
      Meter s.h us.length bs.length tr.retained.length tr.full.length ∧
      (∀ enc, tr.source enc = s.h ++ words enc us ++ [s.b] ++ words enc bs ++ s.last) ∧
      coreProfile tr.answer r n ∧
      NC1.decode (child s.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      n = k + us.length + bs.length ∧ k < n ∧ n ≤ k + 6 ∧ n ≤ 4095 := by
  rw [refinement bits platform] at ok
  obtain ⟨tr,chk⟩ := (Entry.accept_iff hash carrier).mp ok
  obtain ⟨s,us,bs,r,n,k,q,ev,src,profile,dec,cnt,lt,cap,_⟩ := checkedCalls (v:=model v) chk
  have m := meter (v:=v) chk.1 q ev
  have hi := m.total
  exact ⟨tr,s,us,bs,r,n,k,chk,q,ev,m,src,profile,dec,cnt,lt,by omega,cap⟩

#print axioms refinement
#print axioms meter
#print axioms accepted_one
#print axioms accepted
end RetainedEpilogue.Unified.Delegation.Complete
