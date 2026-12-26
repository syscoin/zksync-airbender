import NC4Raw

/-!
SYSCOIN. Construct the sumcheck Plan from the current request alone. Both
the hooked reader and the zero-weight fallback use the same checked packets.
-/
set_option autoImplicit false
namespace NC4.Raw
open Sidecar Replay Syscoin.BabyBear6.E39610A6
open scoped Classical
noncomputable section
attribute [local instance] pPrime quadFact cubicFact

variable {R : Type} {t : Setup.Cache} {ev : List Event} {r : R}

def grab : Nat → (Words → Plan R) → Plan R
  | 0,k => k []
  | n+1,k => .read check fun w => grab n fun ws => k (w::ws)

def read6 (k : L → Plan R) : Plan R := grab 6 fun ws => k (value ws)

theorem grab_steps (n : Nat) (k : Words → Plan R) :
    Walk t (grab n k) ev r ↔
      ∃ ws tail, ws.length = n ∧ (∀ w ∈ ws, check w = true) ∧
        ev = ws.map Event.explicit ++ tail ∧ Walk t (k ws) tail r := by
  induction n generalizing ev k with
  | zero =>
    rw [grab]
    constructor
    · intro h
      exact ⟨[],ev,rfl,by simp,rfl,h⟩
    · rintro ⟨ws,tail,width,_,rfl,h⟩
      rw [List.eq_nil_of_length_eq_zero width] at h ⊢
      exact h
  | succ n ih =>
    rw [grab]
    constructor
    · intro h
      cases h with
      | @explicit _ w k' rest _ valid walk =>
        obtain ⟨ws,tail,len,checked,e,h⟩ := (ih _).mp walk
        refine ⟨w::ws,tail,by rw [List.length_cons,len],?_,?_,h⟩
        · exact List.forall_mem_cons.mpr ⟨valid,checked⟩
        · rw [e]; rfl
    · rintro ⟨ws,tail,width,ok,rfl,h⟩
      obtain ⟨w,xs,rfl,len⟩ := List.length_eq_succ_iff.mp width
      obtain ⟨valid,rest⟩ := List.forall_mem_cons.mp ok
      exact .explicit valid ((ih (fun ys => k (w::ys))).mpr ⟨xs,tail,len,rest,rfl,h⟩)

def literals (x : L) := (packet x).map Event.explicit

theorem read6_steps (k : L → Plan R) :
    Walk t (read6 k) ev r ↔ ∃ x tail, ev = literals x ++ tail ∧ Walk t (k x) tail r := by
  rw [read6,grab_steps]
  constructor
  · rintro ⟨ws,tail,len,ok,rfl,h⟩
    exact ⟨value ws,tail,by rw [literals,packet_decode ws ⟨len,ok⟩],h⟩
  · rintro ⟨x,tail,rfl,h⟩
    have ok := always_canonical x
    exact ⟨packet x,tail,ok.1,ok.2,rfl,by rw [decode_packet]; exact h⟩

theorem read6_then {x : L} {k : L → Plan R} (h : Walk t (k x) ev r) :
    Walk t (read6 k) (literals x ++ ev) r :=
  (read6_steps k).mpr ⟨x,ev,rfl,h⟩

def checkedBlock (req : Request L) (k : Block L → Plan R) (b : Block L) :=
  if satisfies req b then k b else Plan.reject

theorem checked_block {req : Request L} {k : Block L → Plan R} {b : Block L} :
    Walk t (checkedBlock req k b) ev r ↔ satisfies req b ∧ Walk t (k b) ev r := by
  unfold checkedBlock
  split
  · rename_i ok
    exact ⟨fun h => ⟨ok,h⟩,fun h => h.2⟩
  · rename_i no
    constructor
    · intro h; cases h
    · exact fun h => (no h.1).elim

def oneBlock (req : Request L) (k : Block L → Plan R) : Plan R :=
  match req with
  | .whir q =>
    read6 fun a => read6 fun b =>
      let c := tail₂ q a b
      .infer (inferred c) (checkedBlock req k (.whir a b c))
  | .gkr q w =>
    if w = 0 then
      read6 fun a => read6 fun b => read6 fun c => read6 fun d =>
        checkedBlock req k (.gkr a b c d)
    else
      read6 fun a => read6 fun b => read6 fun c =>
        let d := tail₃ q w a b c
        .infer (inferred d) (checkedBlock req k (.gkr a b c d))

def steps : Request L → Block L → List Event
  | .whir _, .whir a b c => literals a ++ (literals b ++ [.inferred (inferred c)])
  | .gkr _ w, .gkr a b c d => literals a ++ (literals b ++ (literals c ++
      (if w = 0 then literals d else [.inferred (inferred d)])))
  | _, _ => []

theorem one_then {req : Request L} {b : Block L} {k : Block L → Plan R}
    (ok : satisfies req b) (after : Walk t (k b) ev r) :
    Walk t (oneBlock req k) (steps req b ++ ev) r := by
  have pass := checked_block.mpr ⟨ok,after⟩
  cases req <;> cases b <;> simp only [satisfies] at ok
  case whir.whir q x y z =>
    have h := (quadratic _ _ _ _).mpr ok
    simp only [oneBlock,steps,List.append_assoc,List.singleton_append]
    apply read6_then (x := x)
    apply read6_then (x := y)
    rw [h]
    exact .inferred pass
  case gkr.gkr q w x y z d =>
    by_cases zero : w = 0
    · simp only [oneBlock,steps,ite_eq_left zero,List.append_assoc]
      exact read6_then (read6_then (read6_then (read6_then pass)))
    · have h := (cubic _ _ _ _ _ _ zero).mpr ok
      simp only [oneBlock,steps,ite_eq_right zero,List.append_assoc,List.singleton_append]
      apply read6_then (x := x)
      apply read6_then (x := y)
      apply read6_then (x := z)
      rw [h]
      exact .inferred pass


theorem one_cases {req : Request L} {k : Block L → Plan R}
    (h : Walk t (oneBlock req k) ev r) :
    ∃ b tail, satisfies req b ∧ ev = steps req b ++ tail ∧ Walk t (k b) tail r := by
  cases req with
  | whir q =>
    rw [oneBlock] at h
    obtain ⟨x,_,rfl,hx⟩ := (read6_steps _).mp h
    obtain ⟨y,_,rfl,hy⟩ := (read6_steps _).mp hx
    cases hy with
    | inferred next =>
      obtain ⟨ok,last⟩ := checked_block.mp next
      exact ⟨_,_,ok,by simp only [steps,List.append_assoc,List.singleton_append],last⟩
  | gkr q w =>
    rw [oneBlock] at h
    split at h
    · rename_i zero
      obtain ⟨x,_,rfl,hx⟩ := (read6_steps _).mp h
      obtain ⟨y,_,rfl,hy⟩ := (read6_steps _).mp hx
      obtain ⟨z,_,rfl,hz⟩ := (read6_steps _).mp hy
      obtain ⟨d,_,rfl,hd⟩ := (read6_steps _).mp hz
      obtain ⟨ok,last⟩ := checked_block.mp hd
      exact ⟨_,_,ok,by simp only [steps,ite_eq_left zero,List.append_assoc],last⟩
    · rename_i nz
      obtain ⟨x,_,rfl,hx⟩ := (read6_steps _).mp h
      obtain ⟨y,_,rfl,hy⟩ := (read6_steps _).mp hx
      obtain ⟨z,_,rfl,hz⟩ := (read6_steps _).mp hy
      cases hz with
      | inferred next =>
        obtain ⟨ok,last⟩ := checked_block.mp next
        exact ⟨_,_,ok,by simp only [steps,ite_eq_right nz,List.append_assoc,List.singleton_append],last⟩

def packets (values : List L) := values.flatMap packet

theorem literal_words (x : L) :
    (literals x).flatMap Event.all = packet x ∧ (literals x).flatMap Event.kept = packet x := by
  unfold literals
  induction packet x with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih => simp [Event.all,Event.kept,ih]

theorem inferred_all (x : L) : Event.all (.inferred (inferred x)) = packet x := inferred_words _

theorem one_words {req : Request L} {b : Block L} (ok : satisfies req b) :
    ∃ kept, emit req b = some kept ∧
      (steps req b).flatMap Event.all = packets b.full ∧
      (steps req b).flatMap Event.kept = packets kept := by
  cases req <;> cases b <;> simp only [satisfies] at ok
  case whir.whir q x y z =>
    refine ⟨[x,y],?_,?_,?_⟩
    · rw [emit,ite_eq_left ((quadratic ..).mpr ok)]
    all_goals simp [steps,List.flatMap_append,(literal_words _).1,(literal_words _).2,
      inferred_all,Event.kept,packets,Block.full]
  case gkr.gkr q w x y z d =>
    by_cases zero : w = 0
    · have q0 := (zero_weight q x y z d).mp (zero ▸ ok)
      refine ⟨[x,y,z,d],?_,?_,?_⟩
      · rw [emit,ite_eq_left zero,ite_eq_left q0]
      all_goals simp [steps,zero,(literal_words _).1,(literal_words _).2,packets,Block.full]
    · refine ⟨[x,y,z],?_,?_,?_⟩
      · rw [emit,ite_eq_right zero,ite_eq_left ((cubic _ _ _ _ _ _ zero).mpr ok)]
      all_goals simp [steps,zero,(literal_words _).1,(literal_words _).2,
        inferred_all,Event.kept,packets,Block.full]

#print axioms grab_steps
#print axioms read6_steps
#print axioms one_then
#print axioms one_cases
#print axioms one_words
end
end NC4.Raw
