import NativeFinalImage

/-! SYSCOIN. Compare successful post-memory results at the actual positive
round guard, without assuming the destination slot or a fixed round count. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
namespace RetainedEpilogue.FinalImage
open NativeChain
open NC4.Sidecar (Word Words)

variable {c : Checks} {digest : Words → Digest} {h xs : Words} {b : Word}
  {out : Receipt} {r n : Nat}

private theorem restore {s : NC1.Regs} {total : Nat}
    (inheritance : NC1.inherit (unified h + b.toNat) (child h).wire = some (s,total))
    (self : s.unified ≠ 0 → s.word / 2 % 2 = 1)
    (final : NC1.finish (advance s) total = some out.wire)
    (core : coreProfile out r n) :
    s = ⟨0,s.unified,0,3⟩ ∧ r = s.unified+1 ∧ s.unified+1 < 2^32 := by
  unfold NC1.inherit at inheritance
  obtain ⟨⟨a,x⟩,dec,next⟩ := Option.bind_eq_some_iff.mp inheritance
  obtain ⟨y,step,eq⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  obtain ⟨_,_,_,cost,_⟩ := (NC1.decode_spec ..).mp dec
  have pos : 0 < x := by unfold NC1.depth at cost; omega
  have bounded : y ≤ 4095 := by
    unfold NC1.charge at step
    split at step
    · cases Option.some.inj step
      omega
    contradiction
  have post := (Prod.mk.inj (Option.some.inj
    (((NC1.finish_spec bounded).mp final).symm.trans core.2))).1
  obtain ⟨pre,succ⟩ := acceptedState self post core.1
  rw [prev_state] at pre
  have depth := ((NC1.decode_spec ..).mp core.2).2.2.1
  exact ⟨pre,succ,by dsimp only [NC1.depth] at depth; omega⟩

private theorem origin (core : coreProfile out r n)
    (ok : full c digest h b xs = some out ∨ finish c digest h b xs = some out) :
    ∃ k total, NC1.inherit (unified h + b.toNat) (child h).wire = some (⟨0,k,0,3⟩,total) ∧
      r = k+1 ∧ k+1 < 2^32 := by
  rcases ok with ok | ok
  · unfold full at ok
    obtain ⟨⟨s,total⟩,inherited,guards⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at guards
    split at guards
    · contradiction
    rename_i valid
    have self : counters s := Decidable.byContradiction fun hbad => valid (.inl hbad)
    split at guards
    · contradiction
    obtain ⟨i,_,next⟩ := Option.bind_eq_some_iff.mp guards
    obtain ⟨wire,done,ret⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj ret
    obtain ⟨pre,rnd,size⟩ := restore inherited self.2.1 done core
    exact ⟨s.unified,total,by rw [inherited,← pre],rnd,size⟩
  · unfold finish at ok
    obtain ⟨⟨s,total⟩,inherited,guards⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at guards
    split at guards
    · contradiction
    rename_i valid
    split at guards
    · contradiction
    split at guards
    · contradiction
    obtain ⟨wire,done,ret⟩ := Option.bind_eq_some_iff.mp guards
    cases Option.some.inj ret
    have self : s.unified ≠ 0 → s.word / 2 % 2 = 1 :=
      fun nz => Decidable.byContradiction fun fail => valid ⟨nz,fail⟩
    obtain ⟨pre,rnd,size⟩ := restore inherited self done core
    exact ⟨s.unified,total,by rw [inherited,← pre],rnd,size⟩

private theorem specialize_at {k total : Nat}
    (inherited : NC1.inherit (unified h + b.toNat) (child h).wire = some (⟨0,k,0,3⟩,total))
    (sz : k+1 < 2^32) :
    full c digest h b xs = some out ↔
    finish c digest h b xs = some out ∧ clean (k+1) (image xs) := by
  have ready : (3:Nat) / 2 % 2 = 1 := rfl
  have early : (3:Nat) / 4 % 2 ≠ 1 := by decide
  simp only [full,finish,inherited,Bind.bind,Option.bind_some,ne_eq,
    write,ready,early, Nat.not_le.mpr sz,not_true_eq_false,or_false,and_false,
    ite_false,ite_true]
  by_cases clean0 : clean (k+1) (image xs)
  · have valid : ¬ (¬ counters ⟨0,k,0,3⟩ ∨ ¬ emptySlots ⟨0,k,0,3⟩ (image xs)) :=
      fun bad => bad.elim (fun neg => neg (canonical_counters _))
        (fun neg => neg ((canonical_slots _ _).mpr clean0))
    rw [ite_eq_right valid,and_iff_left clean0]
    by_cases eq : List.ofFn (c.hash (image xs)) = List.ofFn (child h).digest
    · by_cases absent : List.ofFn (image xs).app = List.ofFn blank
      · simp only [eq,absent,not_true_eq_false,ite_false,ite_true,
          false_or, Option.bind_none,reduceCtorEq]
      by_cases first : k = 0
      · simp only [eq,absent,first,not_true_eq_false,ite_false,ite_true,
          false_or,false_and, Option.bind_some]
      by_cases same : List.ofFn (program digest h) = List.ofFn (image xs).unified <;>
        simp only [eq,absent,first,same,not_true_eq_false,not_false_eq_true,ite_false,
          ite_true,false_or,true_and,Option.bind_some,Option.bind_none,reduceCtorEq]
    · simp only [eq,not_false_eq_true,ite_true,true_or]
  · have invalid : ¬ counters ⟨0,k,0,3⟩ ∨ ¬ emptySlots ⟨0,k,0,3⟩ (image xs) :=
      .inr fun ok => clean0 ((canonical_slots _ _).mp ok)
    rw [ite_eq_left invalid]
    simp only [clean0,and_false,reduceCtorEq]

/-- Exact additional condition at Core's output. A positive unified count
matters because a generic first bridge step writes a different slot. -/
theorem full_iff (core : coreProfile out r n) :
    full c digest h b xs = some out ↔
    finish c digest h b xs = some out ∧ clean r (image xs) := by
  constructor
  · intro ok
    obtain ⟨k,_,inherited,rfl,sz⟩ := origin core (.inl ok)
    exact (specialize_at inherited sz).mp ok
  · rintro ⟨ok,extra⟩
    obtain ⟨k,_,inherited,rfl,sz⟩ := origin core (.inr ok)
    exact (specialize_at inherited sz).mpr ⟨ok,extra⟩

theorem to_finish (core : coreProfile out r n) (ok : full c digest h b xs = some out) :
    finish c digest h b xs = some out :=
  ((full_iff core).mp ok).1

#print axioms full_iff
#print axioms to_finish
end RetainedEpilogue.FinalImage
