import NativeWorkHistoryRead

/-! Check the FF09 audit's public projection without constructing a proof
or a reservation ticket. Launch order is App first. The retained program
history is in reverse order, with repetitions restored by the actual count.
Only the preceding components contribute to a launch's inherited count. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.HistoryFrames
open NativeChain WorkStops.CPU HistoryRead
open NC4.Sidecar (Words)
open NC4.Sparse (bytesOf)
open V33.Guest (Buf)
open ReleaseStream (le32 stateOf)
attribute [local irreducible] V33.Pinned.digest V33.Guest.keccak

def inherited (i total : Nat) : Option (Nat × Nat) :=
  if i = 0 then none else some (i,total)

def priors (i total : Nat) : List Nat → List (Option (Nat × Nat))
  | [] => []
  | c :: cs => inherited i total :: priors (i+1) (total+c) cs

def frame (id : BitVec 64) (bs : Buf) (program : Words) (prior : Option (Nat × Nat)) :=
  decide (le32 (bs.take 40) = some (BitVec.ofNat 32 id.toNat ::
      BitVec.ofNat 32 (id.toNat / 2^32) :: program)) &&
  match prior with
  | none => decide (bs.drop 40 = [])
  | some (i,k) => decide (NC1.depth (previous i) = i ∧
      (stateOf (bs.drop 40)).bind NC1.decode = some (previous i,k))

def rows (id : BitVec 64) :
    List Buf → List Words → List (Option (Nat × Nat)) → Bool
  | [], [], [] => true
  | b :: bs, d :: ds, u :: us => frame id b d u && rows id bs ds us
  | _, _, _ => false

variable {α : Type} {id : BitVec 64} {fs : List Buf} {ds : List Words}
  {us : List (Option (Nat × Nat))} {p : Pipeline} {ns : List Nat}

theorem sizes (ok : rows id fs ds us = true) :
    fs.length = ds.length ∧ fs.length = us.length := by
  induction fs generalizing ds us with
  | nil => cases ds <;> cases us <;> first | exact ⟨rfl,rfl⟩ | contradiction
  | cons b bs ih =>
    cases ds <;> cases us <;> try contradiction
    obtain ⟨d,u⟩ := ih (Bool.and_eq_true_iff.mp ok).2
    exact ⟨congrArg Nat.succ d, congrArg Nat.succ u⟩

theorem prior_count (i k : Nat) (cs : List Nat) :
    (priors i k cs).length = cs.length := by
  induction cs generalizing i k with
  | nil => rfl
  | cons c cs ih => exact congrArg Nat.succ (ih (i+1) (k+c))

theorem aligned (ls : List Layer) (cs : List (Matches.Capture α)) :
    rows id fs (ls.map fun l => List.ofFn l.program) (cs.map Matches.Capture.prior) =
      framesOK id fs ls cs := by
  induction fs generalizing ls cs with
  | nil => cases ls <;> cases cs <;> rfl
  | cons b bs ih =>
    cases ls <;> cases cs <;> try rfl
    simp only [List.map_cons,rows,framesOK,ih]
    rfl

def check (id : BitVec 64) (p : Pipeline) (ns : List Nat) (fs : List Buf) : Bool :=
  decide (4 ≤ ns.length ∧ ns.length ≤ 5 ∧ ns.sum ≤ 54) &&
    ns.all (fun c => decide (0 < c)) &&
    (read p).isSome &&
    decide (p.state = rawState (ns.length - 3)) &&
    rows id fs (programs ns.length).reverse (priors 0 0 ns)

theorem checked (ok : check id p ns fs = true) :
    4 ≤ ns.length ∧ ns.length ≤ 5 ∧ ns.sum ≤ 54 ∧
    (∀ c ∈ ns, 0 < c) ∧ fs.length = ns.length ∧
    p.trustedLayers = bytesOf HistoryRead.fixed ∧ p.artifactLayers = bytesOf HistoryRead.fixed ∧
    p.slots = bytesOf (V33.Pinned.flatten V33.Pinned.approved) ∧
    stateOf p.state = some ⟨0,ns.length - 3,0,3⟩ ∧
    ∃ h, read p = some h ∧ h.expectedDigest = List.ofFn V33.Guest.key := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨⟨lo,hi,cost⟩,pos⟩,⟨h,got⟩⟩,st⟩,rs⟩ := ok
  obtain ⟨trusted,art,slots,_,_,digest⟩ := history got
  exact ⟨lo,hi,cost,pos,(sizes rs).2.trans (prior_count _ _ _),trusted,art,slots,
    by rw [st, raw_state (by omega)],h,got,digest⟩

theorem toFrames (ok : check id p ns fs = true)
    {ls : List Layer} {cs : List (Matches.Capture α)}
    (layers : ls.map (fun l => List.ofFn l.program) = (programs ns.length).reverse)
    (earlier : cs.map Matches.Capture.prior = priors 0 0 ns) :
    framesOK id fs ls cs = true := by
  rw [← aligned,layers,earlier]
  exact (Bool.and_eq_true_iff.mp ok).2

theorem launch_bytes (ok : check id p ns fs = true)
    {ls : List Layer} {cs : List (Matches.Capture α)}
    (layers : ls.map (fun l => List.ofFn l.program) = (programs ns.length).reverse)
    (earlier : cs.map Matches.Capture.prior = priors 0 0 ns) :
    fs.length = ls.length ∧ fs.length = cs.length ∧
    List.Forall₂ (Launched id) fs (ls.zip cs) :=
  frames (toFrames ok layers earlier)

def accept (id : BitVec 64) (p : Pipeline) (ns : List Nat) (fs : List Buf) (meter : Buf) : Bool :=
  check id p ns fs && decide ((stateOf meter).bind NC1.decode =
    some (⟨0,ns.length-3,0,3⟩,ns.sum))

theorem metered {meter : Buf} (ok : accept id p ns fs meter = true) :
    check id p ns fs = true ∧
    ∃ w s, stateOf meter = some w ∧ stateOf p.state = some s ∧
      w = NC1.encoded s ns.sum ∧ NC1.decode w = some (s,ns.sum) ∧
      (NC1.U32.decode (NC1.U32.narrow w)).map NC1.U32.pair = some (s,ns.sum) ∧
      (NC1.U32.programs (NC1.U32.narrow s)).map BitVec.toNat = some ns.length := by
  obtain ⟨good,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨w,raw,nc⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true h)
  obtain ⟨lo,hi,_,_,_,_,_,_,st,_⟩ := checked good
  obtain ⟨first,count,_⟩ := NC1.U32.backed nc
  have depth : NC1.depth ⟨0,ns.length-3,0,3⟩ = ns.length := by
    have eq : ns.length = 4 ∨ ns.length = 5 := by omega
    rcases eq with eq | eq <;> rw [eq] <;> decide
  rw [depth] at count
  exact ⟨good,w,_,raw,st,((NC1.decode_spec ..).mp nc).1,nc,first,count⟩

#print axioms metered
#print axioms sizes
#print axioms prior_count
#print axioms aligned
#print axioms checked
#print axioms toFrames
#print axioms launch_bytes
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.HistoryFrames
