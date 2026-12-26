import NativeBlakeComplete
import NativeBlakeEvidence
import NativeLaterAccepted

/-! SYSCOIN. An accepted modeled ABI call fixes both decoded streams.
Every indexed callback replays on both, with a fresh occurrence for
each draw even when a leaf or an authentication path repeats. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace RetainedEpilogue.Unified.Delegation.Complete
open NC4.Sidecar (Word Words Event Walk stream run)
open NC4.Sidecar.Setup (Cache)
open NC4.Wire (Bytes)
open NativeChain NativeChain.Boundary Counted
open Whir (Opening)
open Whir.Later (blake Closing Extent verify)
variable {A B : Type} {t : Cache} {v : Values A B} {hdr : Words}
    {s z : B} {j : Nat} {es : List Event}

def Inspection (t : Cache) (v : Values A B) (hdr : Words) (j : Nat) (s z : B) (es : List Event) : Prop :=
  ∃ front first later b o r x groups acc a alphas mono qs xs,
    let st := beginRound Blake.hashes o x
    es = front ++ (first ++ later) ∧
    Preamble Blake.hashes hdr b ∧ Readout front o ∧
    Walk t (reader v.blakeGates hdr) front (b.init,o) ∧
    Walk t (initial b.init o) first r ∧ PreambleRead Blake.hashes o x ∧
    History t b.init st st.queries (startScan st) groups acc ∧
    first = x.words.map Event.explicit ++ groups.flatMap Opening.events ∧
    groups.map Opening.query = st.queries ∧ groups.length = 164 ∧
    (groups.map Opening.width).sum = 31816 ∧
    ((groups.map Opening.query).map Whir.Query.q).Perm (List.range 164) ∧
    r = finish st acc ∧ r.initialPrefactor = Ext.one ∧
    Walk t (verify blake o.point r) later () ∧ Extent later 23802 120 0 3318 ∧
    Closing t blake o.point r later a alphas mono qs xs ∧
    a.acc.remaining.length = 2 ∧ a.acc.ood.length = 5 ∧ a.acc.base.length = 370 ∧
    mono.length = 4 ∧ xs.length = 33 ∧
    Whir.Later.agree blake.last mono alphas xs = true ∧
    Ext.equal (Whir.Later.expected a.acc mono) a.claim = true ∧
    b.init.setup = releaseSetup ∧ z = v.blakeUpdate j s b.init o ∧
    77132 ≤ (stream true es).length ∧ 74948 ≤ (stream false es).length ∧
    264 ≤ ABI.implicitWords es ∧ ABI.implicitWords es ≤ 49416

theorem inspect (w : Walk t (callback v.delegation hdr j s) es z) :
    Inspection t v hdr j s z es := by
  obtain ⟨front,first,later,b,o,r,split,pre,shape,read,ini,after,eq,update⟩ := decompose w
  obtain ⟨x,groups,acc,sh,hist,ev,ord,cnt,width,perm,fin,_⟩ := opened ini
  have cr := result_shape Blake.hashes o x acc
  rw [←fin] at cr
  obtain ⟨a,alphas,mono,qs,xs,closed⟩ :=
    Whir.Later.closing (scheme:=blake) shape.coordinates cr.1 after
  have all : a.acc.ood.length + a.acc.base.length = 375 := closed.entries
  have scalar := closed.scalarEntries
  obtain ⟨hi,lo⟩ := every_call w
  exact ⟨front,first,later,b,o,r,x,groups,acc,a,alphas,mono,qs,xs,
    split,pre,shape,read,ini,sh,hist,ev,ord,cnt,width,perm,fin,cr.2.1,after,
    Whir.Later.blake_extent after,closed,closed.coordinates,scalar,by omega,closed.finalCoefficients,
    closed.count,closed.agreement,closed.finalConstraint,eq,update,hi,lo,callback_cost w⟩

def Replays (t : Cache) (v : Values A B) (sl : Slice (State A) B)
    (us : List (Call (State A))) (bs : List (Call B)) (tr : NC4.Sidecar.Receipt Receipt) :=
  ∀ left x right, bs = left ++ x :: right →
    x.index = left.length ∧ Inspection t v sl.h x.index x.before x.after x.events ∧
    ∀ enc, run t enc (callback v.delegation sl.h x.index x.before)
      ((tr.source enc).drop (271 + (words enc us).length + 1 + (words enc left).length)) =
        some ⟨x.after,x.events,words enc right ++ sl.last⟩

theorem inspect_all {sl : Slice (State A) B} {us : List (Call (State A))} {bs : List (Call B)}
    {trace : NC4.Sidecar.Receipt Receipt}
    (q : Partition t (model v) sl us bs) (ev : trace.events = sl.events) :
    Replays t v sl us bs trace := by
  intro left x right cut
  subst bs
  obtain ⟨_,walk,_⟩ := focus q.blakes
  exact ⟨(q.blakeAt ev rfl true).1,inspect (v:=v) (hdr:=sl.h) walk,fun enc => (q.blakeAt ev rfl enc).2⟩

theorem accepted_abi {c : NativeChain.Checks} {digest : Words → Digest}
    {hash : Keccak} {wire carrier : Bytes} (bits : Nat) (platform : 32 ≤ bits) (bad : Word → Word)
    (ok : ABI.accepts (· % (2^bits)) hash bad t (terminal (components (model v)) c digest)
      wire carrier = true) :
    ∃ tr sl us bs r n k,
      checked t (terminal (components (model v)) c digest) hash wire carrier tr ∧
      NC4.Sparse.ManyPilot.decode (wire.drop 4) = some tr.retained ∧
      Partition t (model v) sl us bs ∧ tr.events = sl.events ∧
      Whir.Complete.Replays t (join v) sl us bs tr ∧ Replays t v sl us bs tr ∧
      Meter sl.h us.length bs.length tr.retained.length tr.full.length ∧
      1 ≤ us.length ∧ us.length + bs.length ≤ 6 ∧ bs.length ≤ 5 ∧
      coreProfile tr.answer r n ∧ NC1.decode (child sl.h).wire = some (⟨0,r-1,0,3⟩,k) ∧
      r + 3 ≤ 10 ∧ r + 3 ≤ n ∧ n = k + us.length + bs.length ∧
      k < n ∧ n ≤ k + 6 ∧ n ≤ 4095 := by
  rw [refinement bits platform bad] at ok
  obtain ⟨tr,sl,us,bs,r,n,k,chk,dec,q,ev,rep,lo,a,_,prof,childEq,dep,le,cnt,lt,cap⟩ :=
    Whir.Complete.accepted (v:=join v) ok
  have meter' := meter (v:=v) chk.1 q ev
  have hi := meter'.total
  exact ⟨tr,sl,us,bs,r,n,k,chk,dec,q,ev,rep,inspect_all (v:=v) q ev,meter',by omega,
    hi,by omega,prof,childEq,dep,le,cnt,lt,by omega,cap⟩

#print axioms inspect
#print axioms inspect_all
#print axioms accepted_abi
end RetainedEpilogue.Unified.Delegation.Complete
