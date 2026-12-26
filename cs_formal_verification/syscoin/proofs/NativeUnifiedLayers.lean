import NativeUnifiedRound

/-! SYSCOIN. The repeated dimension-reducing GKR layers. Data flow from
the initial evaluation commitment through the first 270 requests and
twenty final-step checks, stopping just before layer 3. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Gkr

open NC4.Sidecar (Word Words Tail Event Walk Plan stream)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext
open RetainedEpilogue.Counted (explicit_stream)
variable {A : Type} {t : Cache} {es : List Event} {out : A} {h : Hashes}

structure EndRounds where
  seed : Seed
  req : Request
  point : List Elem
  calls : List Request

def rounds (h : Hashes) : List Elem → Seed → Request → (EndRounds → Plan A) → Plan A
  | [],seed,q,k => k ⟨seed,q,[],[]⟩
  | p :: ps,seed,q,k =>
    coefficients q fun ws =>
    requireOK (roundOK q ws) <|
    let (next,r,req) := step h seed p ws
    rounds h ps next req fun m => k {m with point := r::m.point, calls := q::m.calls}

def order (i : Nat) :=
  if i = 4 then [6,7,0,1,2,3,4,5,8,9] else List.range 10

def finalOK (i : Nat) (base : Elem) (endReq : Request) (vals : Words) :=
  let lane := fun j => (order i)[j]?.getD 0
  let a := fun j => get vals (2*lane j)
  let b := fun j => get vals (2*lane j+1)
  let pairs := (List.range 10).map fun j =>
    if j = 2 ∨ j = 4 ∨ j = 6 then add (mul (a j) (b (j+1))) (mul (b j) (a (j+1)))
    else mul (a j) (b j)
  equal (mul (horner pairs base) endReq.weight) endReq.claim

def advanceLayer (h : Hashes) (st : EndRounds) (vals : Words) : Layer :=
  let ch := draw h (h.chain st.seed vals) 2
  let raw := (ch.1.take 12).map reduceRaw
  let last := get raw 0
  let eq := eqs [last]
  let claims := (List.range 10).map fun j => dot (group 2 (vals.drop (12*j))) eq
  ⟨ch.2,last :: st.point,claims,get raw 1⟩

structure Segment where
  layer : Layer
  calls : List Request

def layer (h : Hashes) (i n : Nat) (s : Layer) (k : Segment → Plan A) :=
  requireOK (s.point.length == n) <|
  rounds h s.point s.seed s.request fun m =>
  readFields 120 fun vals =>
  requireOK (finalOK i s.base m.req vals) <|
  k ⟨advanceLayer h m vals,m.calls⟩

def layers (h : Hashes) : List (Nat × Nat) → Layer → (Segment → Plan A) → Plan A
  | [],s,k => k ⟨s,[]⟩
  | (i,n)::xs,s,k => layer h i n s fun head =>
    layers h xs head.layer fun tail => k ⟨tail.layer,head.calls ++ tail.calls⟩

def schedule := (List.range 20).map fun j => (23-j,4+j)
def width (xs : List (Nat × Nat)) := (xs.map Prod.snd).sum

def compression (h : Hashes) (seed : Seed) (evals : Words) :=
  layers (A:=A) h schedule (initial h seed evals)

theorem schedule_charge : width schedule = 270 ∧ schedule.length = 20 := by decide +kernel

def kept (q : Request) := if (normalize q).isSome then 18 else 24

def expense (qs : List Request) := (qs.map kept).sum

theorem expense_cons (q : Request) (qs : List Request) :
    expense (q::qs) = kept q + expense qs := by simp only [expense,List.map_cons,List.sum_cons]

theorem expense_app (xs ys : List Request) :
    expense (xs++ys) = expense xs + expense ys := by
  simp only [expense,List.map_append,List.sum_append]

theorem expense_bounds (qs : List Request) :
    18 * qs.length ≤ expense qs ∧ expense qs ≤ 24 * qs.length := by
  induction qs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons q qs ih =>
    rw [expense_cons,List.length_cons,kept]
    split <;> omega

theorem coeff_width {q : Request} {k : Words → Plan A}
    (w : Walk t (coefficients q k) es out) :
    ∃ front tail ws, es = front ++ tail ∧ (stream true front) = ws ∧
      ws.length = 24 ∧ (stream false front).length = kept q ∧ Walk t (k ws) tail out := by
  unfold coefficients at w
  cases r : normalize q with
  | none =>
    rw [r] at w
    obtain ⟨ws,tail,len,_,rfl,next⟩ := fields_iff.mp w
    exact ⟨_,_,_,rfl,explicit_stream _ _,len,by rw [explicit_stream,len,kept,r]; rfl,next⟩
  | some f =>
    rw [r] at w
    obtain ⟨ws,_,len,_,rfl,next⟩ := fields_iff.mp w
    cases next with
    | inferred k2 =>
      refine ⟨ws.map Event.explicit ++ [.inferred (inferTail f ws)],_,_,?_,?_,?_,?_,k2⟩
      · rw [List.append_assoc]; rfl
      · rw [stream_cat,explicit_stream]; simp [stream,Event.source,Event.all]
      · rw [List.length_append,len,List.length_ofFn]
      · rw [stream_cat,explicit_stream,List.length_append,len,kept,r]; rfl

theorem rounds_width {point : List Elem} {seed : Seed} {q : Request} {k : EndRounds → Plan A}
    (w : Walk t (rounds h point seed q k) es out) :
    ∃ front tail m, es = front ++ tail ∧
      m.calls.length = point.length ∧ m.point.length = point.length ∧
      (stream true front).length = 24 * point.length ∧
      (stream false front).length = expense m.calls ∧
      (point ≠ [] → m.calls.head? = some q) ∧ Walk t (k m) tail out := by
  induction point generalizing es seed q k with
  | nil => exact ⟨[],_,⟨seed,q,[],[]⟩,rfl,rfl,rfl,rfl,rfl,by simp,w⟩
  | cons p ps ih =>
    rw [rounds] at w
    obtain ⟨f,_,ws,rfl,raw,len,bill,next⟩ := coeff_width w
    obtain ⟨_,after⟩ := splitGuard next
    obtain ⟨f',tail,m,rfl,mc,mp,fl,kl,_,last⟩ := ih after
    refine ⟨f++f',tail,{m with point := (step h seed p ws).2.1::m.point,calls := q::m.calls},
        List.append_assoc _ _ _ |>.symm,?_,?_,?_,?_,fun _ => rfl,last⟩
    · exact congrArg Nat.succ mc
    · exact congrArg Nat.succ mp
    · rw [stream_cat,List.length_append,raw,len,fl,List.length_cons]; omega
    · rw [stream_cat,List.length_append,bill,kl]; exact (expense_cons ..).symm

theorem first_saves {s : Layer} {qs : List Request} (head : qs.head? = some s.request) :
    expense qs + 6 ≤ 24 * qs.length := by
  cases qs with
  | nil => contradiction
  | cons q qs =>
    have upper := (expense_bounds qs).2
    have eq : q = s.request := Option.some.inj head
    rw [eq,expense_cons,kept,norm_first,List.length_cons]
    simp only [Option.isSome_some,↓reduceIte]
    omega

theorem layer_width {s : Layer} {i n : Nat} {k : Segment → Plan A}
    (pos : 0 < n) (w : Walk t (layer h i n s k) es out) :
    ∃ front tail m, es = front ++ tail ∧ m.calls.length = n ∧
      (stream true front).length = 24 * n + 120 ∧
      (stream false front).length = expense m.calls + 120 ∧
      expense m.calls + 6 ≤ 24 * n ∧ Walk t (k m) tail out := by
  obtain ⟨guard,w1⟩ := splitGuard w
  rw [beq_iff_eq] at guard
  obtain ⟨f,_,m,rfl,count,_,fl,kl,first,next⟩ := rounds_width w1
  obtain ⟨xs,tail,len,_,rfl,w2⟩ := fields_iff.mp next
  obtain ⟨_,after⟩ := splitGuard w2
  have nonempty : s.point ≠ [] := by intro e; rw [e] at guard; simp at guard; omega
  have save := first_saves (first nonempty)
  rw [count,guard] at save
  refine ⟨f++xs.map Event.explicit,tail,⟨advanceLayer h m xs,m.calls⟩,
    (List.append_assoc ..).symm,count.trans guard,?_,?_,save,after⟩
  · rw [stream_cat,List.length_append,explicit_stream,fl,guard,len]
  · rw [stream_cat,List.length_append,explicit_stream,kl,len]

theorem layers_width {s : Layer} {xs : List (Nat × Nat)} {k : Segment → Plan A}
    (pos : ∀ x ∈ xs, 0 < x.2) (w : Walk t (layers h xs s k) es out) :
    ∃ front tail m, es = front ++ tail ∧ m.calls.length = width xs ∧
      (stream true front).length = 24 * width xs + 120 * xs.length ∧
      (stream false front).length = expense m.calls + 120 * xs.length ∧
      expense m.calls + 6 * xs.length ≤ 24 * width xs ∧ Walk t (k m) tail out := by
  induction xs generalizing es s k with
  | nil => exact ⟨[],es,⟨s,[]⟩,rfl,rfl,rfl,rfl,Nat.le_refl _,w⟩
  | cons pair xs ih =>
    obtain ⟨i,n⟩ := pair
    rw [List.forall_mem_cons] at pos
    rw [layers] at w
    obtain ⟨f,_,m,rfl,len,fl,kl,bound,next⟩ := layer_width pos.1 w
    obtain ⟨g,tail,m',rfl,len',fl',kl',bound',after⟩ := ih pos.2 next
    have width_eq : width ((i,n)::xs) = n + width xs := by simp [width]
    refine ⟨f++g,tail,⟨m'.layer,m.calls++m'.calls⟩,(List.append_assoc ..).symm,?_,?_,?_,?_,after⟩
    · simp only [List.length_append,len,len',width_eq]
    · rw [width_eq,stream_cat,List.length_append,fl,fl',List.length_cons]; omega
    · dsimp only
      rw [stream_cat,List.length_append,kl,kl',expense_app,List.length_cons]; omega
    · dsimp only
      rw [expense_app,width_eq,List.length_cons]; omega

theorem compression_width {seed : Seed} {evals : Words} {k : Segment → Plan A}
    (w : Walk t (compression h seed evals k) es out) :
    ∃ front tail m, es = front ++ tail ∧ m.calls.length = 270 ∧
      (stream true front).length = 8880 ∧
      (stream false front).length = expense m.calls + 2400 ∧
      7260 ≤ (stream false front).length ∧ (stream false front).length ≤ 8760 ∧
      Walk t (k m) tail out := by
  have pos : ∀ x ∈ schedule, 0 < x.2 := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    change 0 < 4+j
    omega
  obtain ⟨f,g,m,rfl,len,fl,kl,bound,after⟩ := layers_width pos w
  rw [schedule_charge.1] at len
  rw [schedule_charge.1,schedule_charge.2] at fl bound
  rw [schedule_charge.2] at kl
  have lo := (expense_bounds m.calls).1
  exact ⟨f,g,m,rfl,len,fl,kl,by omega,by omega,after⟩

#print axioms compression_width
#print axioms first_saves
#print axioms coeff_width
#print axioms rounds_width
end RetainedEpilogue.Unified.Gkr
