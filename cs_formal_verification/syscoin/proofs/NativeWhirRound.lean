import NativeWhirValues

/-! SYSCOIN. The constructive scan uses the exact interleaving of leaf
data and independent Merkle stacks. The positive decomposition works
for either stream mode, including repeated queries and cache misses. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace RetainedEpilogue.Unified.Whir
open NC4.Sidecar (Words Event Plan Walk stream run run_complete)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Counted (explicit_stream)

variable {t : Cache} {p : Initial} {s : Starting} {a b : Pending}
  {es : List Event} {o : Gkr.Output} {qs : List Query}

theorem bind_join {A B : Type} {plan : Plan A} {k : A → Plan B}
    {left right : List Event} {x : A} {y : B}
    (firstStep : Walk t plan left x) (next : Walk t (k x) right y) :
    Walk t (bind plan k) (left ++ right) y := by
  induction firstStep with
  | done _ => exact next
  | explicit valid _ ih => exact .explicit valid (ih next)
  | inferred _ ih => exact .inferred (ih next)
  | cached _ ih => exact .cached (ih next)

structure Opening where
  query : Query
  state : Pending
  next : Nat
  proof : Triple
  events : List Event

def Opening.width (x : Opening) := x.proof.words.length

inductive History (t : Cache) (p : Initial) (s : Starting) :
    List Query → Pending → List Opening → Pending → Prop
  | done (a : Pending) : History t p s [] a [] a
  | step {q : Query} {qs : List Query} {a b : Pending} {x : Triple} {f : List Event}
      {xs : List Opening}
      (read : Walk t (openThree p q.tree (successor qs) a.prev a.paths) f x)
      (tail : History t p s qs (Whir.step s a q x) xs b) :
      History t p s (q::qs) a (⟨q,a,successor qs,x,f⟩::xs) b

theorem scan_iff :
    Walk t (scan p s qs a) es b ↔
    ∃ xs, History t p s qs a xs b ∧ es = xs.flatMap Opening.events := by
  constructor
  · intro w
    induction qs generalizing a es with
    | nil => rw [scan] at w; cases w; exact ⟨[],.done _,rfl⟩
    | cons q qs ih =>
      rw [scan] at w
      obtain ⟨x,f,rest,rfl,firstStep,tail⟩ := splitBind w
      obtain ⟨xs,h,rfl⟩ := ih tail
      exact ⟨_,.step firstStep h,rfl⟩
  · rintro ⟨xs,h,rfl⟩
    induction h with
    | done => exact .done _
    | step read _ ih => rw [scan]; exact bind_join read ih

theorem leaf_lower {n i j : Nat} {ws : Words} {prev : Option Nat} {saved : Saved}
    {x : Leaf} (w : Walk t (leaf n ws i j prev saved) es x) (enc : Bool) :
    2*n ≤ (stream enc es).length := by
  obtain ⟨len,_,tail,rfl,_⟩ := leaf_shape w
  rw [stream_cat,List.length_append,explicit_stream,len]
  omega

theorem group_lower {i j : Nat} {s : Paths} {prev : Option Nat} {x : Triple}
    (w : Walk t (openThree p i j prev s) es x) (enc : Bool) :
    212 ≤ (stream enc es).length := by
  obtain ⟨e0,e1,e2,rfl,m,wit,z⟩ := (interleaved w).split
  have hm : 76 ≤ (stream enc e0).length := leaf_lower m enc
  have hw : 116 ≤ (stream enc e1).length := leaf_lower wit enc
  have hz : 20 ≤ (stream enc e2).length := leaf_lower z enc
  rw [stream_cat,List.length_append,stream_cat,List.length_append]
  omega

variable {xs : List Opening}

theorem History.order (h : History t p s qs a xs b) :
    xs.map Opening.query = qs ∧ xs.length = qs.length ∧
    (xs.map Opening.width).sum = 212 * qs.length ∧
    (∀ enc, 212 * qs.length ≤ (stream enc (xs.flatMap Opening.events)).length) := by
  induction h with
  | done => exact ⟨rfl,rfl,rfl,fun _ => Nat.zero_le _⟩
  | @step q qs a b x f xs read _ ih =>
    have wd : x.words.length = 212 := (interleaved read).width
    refine ⟨by simp only [List.map_cons,ih.1],by simp only [List.length_cons,ih.2.1],?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,Opening.width,wd,ih.2.2.1,List.length_cons]; omega
    · intro enc
      have lo := group_lower read enc
      have tail := ih.2.2.2 enc
      rw [List.flatMap_cons,stream_cat,List.length_append,List.length_cons]
      dsimp only
      omega

theorem History.checks (h : History t p s qs a xs b) :
    ∀ x ∈ xs, Interleave t p x.query.tree x.next x.state.prev x.state.paths x.events x.proof := by
  induction h with
  | done => simp
  | step read _ ih =>
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl|mem
    · exact interleaved read
    · exact ih _ mem

abbrev setupRound (o : Gkr.Output) (x : Input) := beginRound Blake.hashes o x

structure Evidence (t : Cache) (p : Initial) (o : Gkr.Output) (es : List Event)
    (r : Result) (x : Input) (xs : List Opening) (b : Pending) : Prop where
  input : x.shape
  work : Guards Blake.hashes o x
  trace : es = x.events o ++ xs.flatMap Opening.events
  openings : History t p (setupRound o x) (setupRound o x).queries (initial (setupRound o x)) xs b
  output : r = finish (setupRound o x) b

theorem round_iff {r : Result} :
    Walk t (round p o) es r ↔ ∃ x xs b, Evidence t p o es r x xs b := by
  constructor
  · intro w
    obtain ⟨x,_,sh,guards,rfl,next⟩ := preamble_iff.mp w
    obtain ⟨b,_,_,rfl,walk,done⟩ := splitBind next
    cases done
    obtain ⟨xs,h,rfl⟩ := scan_iff.mp walk
    exact ⟨x,xs,b,⟨sh,guards,by rw [List.append_nil],h,rfl⟩⟩
  · rintro ⟨x,xs,b,⟨sh,guards,rfl,h,rfl⟩⟩
    refine preamble_iff.mpr ⟨x,_,sh,guards,rfl,?_⟩
    have scanOk := scan_iff.mpr ⟨xs,h,rfl⟩
    exact (List.append_nil _ ▸ bind_join (k:=fun a => .done (finish (setupRound o x) a)) scanOk (.done _) : _)

theorem measured {r : Result} {x : Input} (ok : Evidence t p o es r x xs b) :
    xs.length = 201 ∧ (xs.map Opening.width).sum = 42612 ∧ r.baseEntries.length = 201 ∧
    (stream true es).length ≥ 42770 ∧ (stream false es).length ≥ 42764 ∧
    (∀ enc suffix, run t enc (round p o) (stream enc es ++ suffix) = some ⟨r,es,suffix⟩) := by
  have cnt : (setupRound o x).queries.length = 201 := length _
  obtain ⟨_,n,fields,minimal⟩ := ok.openings.order
  rw [cnt] at n fields minimal
  obtain ⟨lf,lk⟩ := span ok.input o
  refine ⟨n,fields,ok.output ▸ count _ _ _ _,?_,?_,run_complete (round_iff.mpr ⟨x,xs,b,ok⟩)⟩
  · rw [ok.trace,stream_cat,List.length_append,lf]
    have := minimal true
    omega
  · rw [ok.trace,stream_cat,List.length_append,lk]
    have := minimal false
    omega

#print axioms scan_iff
#print axioms round_iff
#print axioms measured
end RetainedEpilogue.Unified.Whir
