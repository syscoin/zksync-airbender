import NativeFinalReceipt
import NativeUnified

/-! SYSCOIN. Preserve every event in the same terminal walk, including
inferred and cached words. The extra checks can be read off its retained
suffix, without a separately supplied parsed preimage. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

namespace RetainedEpilogue.FinalImage
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Words Event Plan Walk)
open NC4.Sidecar.Setup (Cache)
variable {A B : Type} {t : Cache} {g : ComponentChecks A B}
  {c : Checks} {digest : Words → Digest} {out : Receipt} {r n : Nat}

abbrev EndCheck := Words → Word → Words → Option Receipt

/-- Factor just the final check out of the existing terminal reader. -/
def plan (g : ComponentChecks A B) (f : EndCheck) : Plan Receipt :=
  readN 271 fun h =>
  requireOK (validHead h) <|
  bind (g.machines h) fun a =>
  .read (fun b => decide (unified h + b.toNat ≤ 4095)) fun b =>
  bind (g.blake h a b) fun d =>
  readN 5 fun z =>
  requireOK (z == List.replicate 5 0) <|
  .read (fun _ => true) fun lo =>
  .read (fun _ => true) fun hi =>
  requireOK (g.memory h a b d lo hi) <|
  readN 64 fun xs => close (f h b xs)

def exactTerminal (g : ComponentChecks A B) (c : Checks) (digest : Words → Digest) :=
  plan g (full c digest)

theorem normalized :
    plan g (finish c digest) = terminal g c digest := rfl

private theorem joinBind {p : Plan A} {k : A → Plan B} {front tail : List Event}
    {x : A} {y : B} (wa : Walk t p front x) (wb : Walk t (k x) tail y) :
    Walk t (bind p k) (front ++ tail) y := by
  induction wa with
  | done _ => exact wb
  | explicit valid _ ih => exact .explicit valid (ih wb)
  | inferred _ ih => exact .inferred (ih wb)
  | cached _ ih => exact .cached (ih wb)

theorem plan_iff {f : EndCheck} {es : List Event} :
    Walk t (plan g f) es out ↔
    ∃ s, Matched t g s ∧ es = s.events ∧ f s.h s.b s.xs = some out := by
  constructor
  · intro w
    unfold plan at w
    obtain ⟨h,_,len,rfl,w1⟩ := splitRead w
    obtain ⟨head,w2⟩ := splitGuard w1
    obtain ⟨a,uWalk,_,rfl,first,w3⟩ := splitBind w2
    cases w3 with
    | @explicit _ b _ _ _ valid w4 =>
      obtain ⟨d,bWalk,_,rfl,second,w5⟩ := splitBind w4
      obtain ⟨z,_,_,rfl,w6⟩ := splitRead w5
      obtain ⟨hz,w7⟩ := splitGuard w6
      have heq : z = List.replicate 5 0 := eq_of_beq hz
      subst z
      cases w7 with
      | @explicit _ lo _ _ _ _ w8 =>
        cases w8 with
        | @explicit _ hi _ _ _ _ w9 =>
          obtain ⟨mem,w10⟩ := splitGuard w9
          obtain ⟨xs,_,n,rfl,w11⟩ := splitRead w10
          obtain ⟨ok,rfl⟩ := close_ok w11
          refine ⟨⟨h,a,uWalk,b,d,bWalk,lo,hi,xs⟩,
            ⟨len,head,first,of_decide_eq_true valid,second,mem,n⟩,?_,ok⟩
          simp [Slice.events,Slice.last]
  · rintro ⟨s,ok,rfl,done⟩
    unfold plan Slice.events Slice.last
    simp only [List.map_append,List.append_assoc,List.cons_append,List.nil_append]
    refine Unified.read_iff.mpr ⟨s.h,_,ok.headlen,rfl,?_⟩
    rw [requireOK,ite_eq_left ok.headOK]
    refine joinBind ok.first (.explicit (decide_eq_true ok.cap) (joinBind ok.second ?_))
    refine Unified.read_iff.mpr ⟨List.replicate 5 0,_,List.length_replicate,rfl,?_⟩
    rw [requireOK,ite_eq_left (by simp)]
    refine .explicit rfl (.explicit rfl ?_)
    rw [requireOK,ite_eq_left ok.memory]
    refine Unified.read_iff.mpr ⟨s.xs,[],ok.tailLen,(List.append_nil _).symm,?_⟩
    rw [done,close]
    exact .done _

def lastImage (kept : Words) := image (kept.drop (kept.length - 64))

theorem lastImage_eq {s : Slice A B} (ok : Matched t g s) :
    lastImage (s.events.flatMap Event.kept) = image s.xs := by
  rw [lastImage,retained,Slice.last,← List.append_assoc,List.length_append,ok.tailLen,
    Nat.add_sub_cancel,List.drop_left]

theorem walk_iff {es : List Event} (core : coreProfile out r n) :
    Walk t (exactTerminal g c digest) es out ↔
    Walk t (terminal g c digest) es out ∧ clean r (lastImage (es.flatMap Event.kept)) := by
  rw [exactTerminal,← normalized,plan_iff,plan_iff]
  constructor
  · rintro ⟨s,ok,rfl,done⟩
    obtain ⟨pass,extra⟩ := (full_iff core).mp done
    exact ⟨⟨s,ok,rfl,pass⟩,by rw [lastImage_eq ok]; exact extra⟩
  · rintro ⟨⟨s,ok,rfl,pass⟩,extra⟩
    rw [lastImage_eq ok] at extra
    exact ⟨s,ok,rfl,(full_iff core).mpr ⟨pass,extra⟩⟩

variable {wire carrier : NC4.Wire.Bytes} {rec : NC4.Sidecar.Receipt Receipt} {hash : Keccak}

theorem wire_iff (core : coreProfile rec.answer r n) :
    NC4.Wire.verify t (exactTerminal g c digest) wire = some rec ↔
    NC4.Wire.verify t (terminal g c digest) wire = some rec ∧ clean r (lastImage rec.retained) := by
  rw [NC4.Wire.verify_iff,NC4.Wire.verify_iff, NC4.Sidecar.accepted, NC4.Sidecar.accepted,
    walk_iff core]
  change (_ ∧ _ ∧ _ ∧ (_ ∧ clean r (lastImage rec.retained)) ∧ _) ↔ _
  constructor
  · rintro ⟨a,b,c,⟨w,h⟩,tail⟩
    exact ⟨⟨a,b,c,w,tail⟩,h⟩
  · rintro ⟨⟨a,b,c,w,tail⟩,h⟩
    exact ⟨a,b,c,⟨w,h⟩,tail⟩

/-- The normalized projection keeps the very same wire, carrier, cache,
event list, receipt and answer. It can be fed directly to the prior root lemmas. -/
theorem to_checked
    (src : checked t (exactTerminal g c digest) hash wire carrier rec) :
    checked t (terminal g c digest) hash wire carrier rec := by
  obtain ⟨r,n,profile⟩ := src.2.1
  exact ⟨((wire_iff (r := r) (n := n) profile).mp src.1).1,src.2⟩

#print axioms normalized
#print axioms plan_iff
#print axioms lastImage_eq
#print axioms walk_iff
#print axioms wire_iff
#print axioms to_checked
end RetainedEpilogue.FinalImage
