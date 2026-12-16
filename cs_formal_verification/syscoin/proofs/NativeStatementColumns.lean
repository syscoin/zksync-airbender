import NativeStatementDraw

/-! SYSCOIN. Equality of all 42 header words agrees with equality of
the six Ext6 linearization challenges and the additive Ext6 part at
the same slots. The exact lengths rule out implicit zero padding. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000
namespace RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Words Word)
open RetainedEpilogue.Unified.Ext

def same (xs ys : Words) :=
  (∀ j : Fin 6, (get xs j.val).raw = (get ys j.val).raw) ∧
  (get xs 6).raw = (get ys 6).raw

theorem read_at {xs : Words} (n : Nat) (len : xs.length = 42) (lt : n < 42) :
    xs[n]? = some (get xs (n/6) ⟨n%6,Nat.mod_lt _ (by decide +kernel)⟩) := by
  rw [Ext.get,packed_raw,atWord]
  dsimp only
  rw [Nat.add_comm,Nat.mod_add_div,List.getElem?_eq_getElem (by omega)]
  rfl

theorem agrees {xs ys : Words} (a : xs.length = 42) (b : ys.length = 42) :
    xs = ys ↔ same xs ys := by
  constructor
  · intro eq
    subst ys
    exact ⟨fun _ => rfl,rfl⟩
  · rintro ⟨linear,constant⟩
    apply List.ext_getElem?
    intro n
    by_cases lt : n < 42
    · rw [read_at n a lt,read_at n b lt]
      by_cases key : n/6 < 6
      · rw [linear ⟨n/6,key⟩]
      · rw [show n/6 = 6 by omega,constant]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem recognized {hdr : Words} {seed : Seed} {lo hi : Word} (len : hdr.length = 271) :
    challengeOK hdr seed lo hi = true ↔
    ((workSeed seed lo hi) 0).toNat ≤ 8191 ∧
    same (externalWords hdr) (challenges (workSeed seed lo hi)) := by
  have width : (externalWords hdr).length = 42 := by
    rw [externalWords,List.length_take,List.length_drop,len]
    rfl
  rw [challengeOK_iff,agrees width (canonical_draw _).1]

theorem canonical_header {hdr : Words} {seed : Seed} {lo hi : Word}
    (ok : challengeOK hdr seed lo hi) :
    (externalWords hdr).length = 42 ∧ (externalWords hdr).all canonical = true := by
  rw [(challengeOK_iff.mp ok).2]
  exact canonical_draw _

#print axioms read_at
#print axioms agrees
#print axioms recognized
#print axioms canonical_header
end RetainedEpilogue.Unified.Statement
