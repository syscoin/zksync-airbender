import NativeStatementChallenge

/-! SYSCOIN. Relate the finite six-digest materialization to the Rust
iterator's lane numbers. The theorem exposes, in the original header,
each of the seven six-limb elements at its exact transcript coordinate.
No uniformity or grinding bound is used. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Word Words)

def advance (s : Seed) : Nat → Seed
  | 0 => s
  | k+1 => advance (Blake.hashes.hash (List.ofFn s)) k

def lane (s : Seed) (i : Nat) :=
  advance s (i/8) ⟨i%8,Nat.mod_lt _ (by decide +kernel)⟩

theorem draw_at (s : Seed) (n k : Nat) (j : Fin 8) (bound : k < n) :
    (Gkr.draw Blake.hashes s n).1[8*k+j.val]? = some (advance s k j) := by
  induction k generalizing s n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Gkr.draw]
      dsimp only
      rw [List.getElem?_append_left (by rw [List.length_ofFn];omega)]
      simp only [Nat.mul_zero,Nat.zero_add,List.getElem?_ofFn,j.isLt,dite_eq_left,advance]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hn : n ≠ 0 := by omega
      rw [Gkr.draw]
      simp only [hn,↓reduceIte]
      rw [List.getElem?_append_right (by rw [List.length_ofFn];omega),List.length_ofFn,
        show 8*(k+1)+j.val-8 = 8*k+j.val by omega,advance]
      exact ih _ n (by omega)

theorem lane_at (s : Seed) {i : Nat} (hi : i < 48) :
    (Gkr.draw Blake.hashes s 6).1[i]? = some (lane s i) := by
  have h := draw_at s 6 (i/8) ⟨i%8,Nat.mod_lt _ (by decide +kernel)⟩ (by omega)
  dsimp only at h
  rw [Nat.add_comm,Nat.mod_add_div] at h
  exact h

theorem challenge_at (s : Seed) {i : Nat} (hi : i < 42) :
    (challenges s)[i]? = some (reduceRaw (lane s (1+i))) := by
  rw [challenges,List.getElem?_map,raw,List.getElem?_take,ite_eq_left hi,
    List.getElem?_drop,lane_at s (by omega)]
  rfl

theorem matched {hdr : Words} {seed : Seed} {lo hi : Word} :
    challengeOK hdr seed lo hi = true ↔
    (workSeed seed lo hi 0).toNat ≤ 8191 ∧ (externalWords hdr).length = 42 ∧
    ∀ i < 42, hdr[227+i]? = some (reduceRaw (lane (workSeed seed lo hi) (1+i))) := by
  rw [challengeOK_iff]
  constructor
  · rintro ⟨work,eq⟩
    refine ⟨work,eq ▸ ?_,?_⟩
    · exact (canonical_draw _).1
    · intro i bound
      have n := congrArg (fun ws : Words => ws[i]?) eq
      rw [challenge_at _ bound] at n
      rw [externalWords,List.getElem?_take,ite_eq_left (show i < externWords from bound),
        List.getElem?_drop] at n
      exact n
  · rintro ⟨work,len,rows⟩
    refine ⟨work,List.ext_getElem? ?_⟩
    intro i
    by_cases bound : i < 42
    · rw [challenge_at _ bound,externalWords,List.getElem?_take,
        ite_eq_left (show i < externWords from bound),List.getElem?_drop]
      exact rows _ bound
    · rw [List.getElem?_eq_none (by rw [len];omega),
        List.getElem?_eq_none (by rw [(canonical_draw _).1];omega)]

theorem column {hdr : Words} {seed : Seed} {lo hi : Word}
    (ok : challengeOK hdr seed lo hi) (j : Fin 7) (i : Fin 6) :
    (Ext.get (externalWords hdr) j.val i).toNat =
      (lane (workSeed seed lo hi) (1 + (6*j.val+i.val))).toNat % prime := by
  rw [(challengeOK_iff.mp ok).2,Ext.get,Ext.packed_raw,atWord,
    challenge_at _ (by omega)]
  exact (reduce_raw _).1

theorem unique {hdr hdr' : Words} {seed : Seed} {lo hi : Word}
    (a : challengeOK hdr seed lo hi) (b : challengeOK hdr' seed lo hi) :
    externalWords hdr = externalWords hdr' :=
  (challengeOK_iff.mp a).2.trans (challengeOK_iff.mp b).2.symm

#print axioms draw_at
#print axioms lane_at
#print axioms challenge_at
#print axioms matched
#print axioms column
#print axioms unique
end RetainedEpilogue.Unified.Statement
