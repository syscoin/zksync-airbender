import NativeLaterPlan

/-! SYSCOIN. Exact decomposition of accepted later WHIR streams. The
only variable word count is the number of supplied eight-word sibling
digests. Repeated queries still carry the full leaf payload. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace RetainedEpilogue.Unified.Whir.Later
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext
open RetainedEpilogue.Counted (explicit_stream)

def Phase.minimum (p : Phase) (n : Nat) := if p.multi then 0 else p.depth*n
def Phase.lower (p : Phase) := p.minimum p.n
def Phase.upper (p : Phase) := p.depth*p.n

def Extent (es : List Event) (fixed extra lo hi : Nat) :=
  ∃ k, lo ≤ k ∧ k ≤ hi ∧
    (stream false es).length = fixed + 8*k ∧ (stream true es).length = fixed + extra + 8*k

theorem Extent.add {xs ys : List Event} {a b c d e f g h : Nat}
    (x : Extent xs a b c d) (y : Extent ys e f g h) :
    Extent (xs++ys) (a+e) (b+f) (c+g) (d+h) := by
  obtain ⟨i,_,_,_,_⟩ := x
  obtain ⟨j,_,_,_,_⟩ := y
  refine ⟨i+j,by omega,by omega,?_,?_⟩ <;> rw [stream_cat,List.length_append] <;> omega

variable {t : Cache} {p : Phase} {s v : State} {es : List Event} {qs : List Query}
  {cap : Words} {prev : Option Nat} {saved : Saved} {rev xs : List Opened}

theorem scan_shape (dep : p.depth ≠ 21) (w : Walk t (scan p cap qs prev saved rev) es xs) :
    Extent es (96*qs.length) 0 (p.minimum qs.length) (p.depth*qs.length) ∧
    ∃ tail, xs = rev.reverse ++ tail ∧ tail.map Opened.query = qs ∧
      ∀ z ∈ tail, z.data.length = 96 ∧ z.data.all canonical = true := by
  induction qs generalizing rev prev saved es with
  | nil =>
    rw [scan] at w
    cases w
    refine ⟨⟨0,?_,by omega,rfl,rfl⟩,[],by rw [List.append_nil],rfl,by simp⟩
    simp [Phase.minimum]
  | cons q qs ih =>
    rw [scan] at w
    obtain ⟨x,a,b,rfl,wa,wb⟩ := splitBind w
    obtain ⟨len,ok,pathEvents,rfl,_,same,k,klen,hi,off⟩ := leaf_shape dep wa
    obtain ⟨⟨j,l,h,ret,full⟩,tail,split,Qs,fields⟩ := ih wb
    constructor
    · refine ⟨k+j,?_,?_,?_,?_⟩
      · unfold Phase.minimum at *
        cases mode : p.multi
        · simp only [mode,Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.mul_succ] at l ⊢
          have := off mode
          omega
        · simp
      · rw [List.length_cons,Nat.mul_succ];omega
      · simp only [stream_cat,explicit_stream,List.length_append,List.length_cons,len,klen]
        omega
      · simp only [stream_cat,explicit_stream,List.length_append,List.length_cons,len,same,klen]
        omega
    · refine ⟨⟨q,x.data⟩::tail,?_,by rw [List.map_cons,Qs],?_⟩
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using split
      · intro z mem
        rcases List.mem_cons.mp mem with rfl | h
        · exact ⟨len,ok⟩
        · exact fields z h

theorem samples_shape {seed : Seed} (h : p.room)
    (w : Walk t (samples p cap seed) es xs) :
    Extent es (96*p.n) 0 p.lower p.upper ∧ xs.map Opened.query = ordered p seed ∧
    xs.length = p.n ∧ ∀ z ∈ xs, z.data.length = 96 ∧ z.data.all canonical = true := by
  have dep : p.depth ≠ 21 := by simp only [Phase.room,decide_eq_true_eq] at h;omega
  obtain ⟨size,ys,hys,a,b⟩ := scan_shape dep w
  subst xs
  rw [length] at size
  have len : ys.length = p.n := by rw [← List.length_map (f:=Opened.query),a,length]
  exact ⟨size,a,len,b⟩

theorem sample_shape {x : Sample} (w : Walk t (sample p s) es x) :
    Extent es 138 0 0 0 ∧ x.newCap.length = 128 := by
  obtain ⟨cap,_,lc,rfl,w0⟩ := splitRead w
  obtain ⟨n,_,ln,rfl,w1⟩ := splitRead w0
  obtain ⟨_,w2⟩ := splitGuard w1
  obtain ⟨vs,_,lv,_,rfl,w3⟩ := fields_iff.mp w2
  obtain ⟨m,_,lm,rfl,w4⟩ := splitRead w3
  obtain ⟨_,w5⟩ := splitGuard w4
  cases w5
  refine ⟨⟨0,by omega,by omega,?_,?_⟩,lc⟩ <;>
    simp only [List.append_nil,stream_cat,explicit_stream,List.length_append,lc,ln,lv,lm]

theorem coeffs_shape {scheme : Scheme} {c : List Elem × Seed}
    (w : Walk t (coeffs scheme s) es c) :
    Extent es (scheme.monomials*6+2) 0 0 0 ∧ c.1.length = scheme.monomials := by
  obtain ⟨xs,_,lx,_,rfl,w0⟩ := fields_iff.mp w
  obtain ⟨nonce,_,ln,rfl,w1⟩ := splitRead w0
  obtain ⟨_,w2⟩ := splitGuard w1
  cases w2
  refine ⟨⟨0,by omega,by omega,?_,?_⟩,?_⟩
  · rw [List.append_nil,stream_cat,explicit_stream,explicit_stream,List.length_append,lx,ln]
  · rw [List.append_nil,stream_cat,explicit_stream,explicit_stream,List.length_append,lx,ln]
  · simp only [group,List.length_map,List.length_range]

theorem folds_shape {x : State × List Elem} (w : Walk t (folds p 4 s) es x) :
    Extent es 56 24 0 0 := by
  obtain ⟨k,f,_,_⟩ := folds_width w
  exact ⟨0,by omega,by omega,k,f⟩

theorem internal_shape (h : p.room) (w : Walk t (internal p s) es v) :
    Extent es (194+96*p.n) 24 p.lower p.upper ∧ v.cap.length = 128 := by
  obtain ⟨a,_,_,rfl,w0,w1⟩ := splitBind w
  obtain ⟨b,_,_,rfl,w2,w3⟩ := splitBind w1
  obtain ⟨_,_,_,rfl,w4,w5⟩ := splitBind w3
  cases w5
  rw [List.append_nil]
  have result := (folds_shape w0).add ((sample_shape w2).1.add (samples_shape h w4).1)
  refine ⟨?_,(sample_shape w2).2⟩
  simpa only [←Nat.add_assoc,Nat.zero_add] using result

theorem finish_shape {scheme : Scheme} (h : scheme.last.room)
    (w : Walk t (finish scheme s) es ()) :
    Extent es (58+scheme.monomials*6+96*scheme.last.n) 24 scheme.last.lower scheme.last.upper := by
  obtain ⟨_,_,_,_,_,_,rfl,w0,w1,w2,_,_⟩ := final_checks w
  have result := (folds_shape w0).add ((coeffs_shape w1).1.add (samples_shape h w2).1)
  rw [show 58+scheme.monomials*6+96*scheme.last.n =
    56+(scheme.monomials*6+2+96*scheme.last.n) by omega]
  simpa only [Nat.zero_add] using result

theorem rounds_shape {ps : List Phase} (h : ps.all Phase.room)
    (w : Walk t (rounds ps s) es v) :
    Extent es (194*ps.length + 96*(ps.map Phase.n).sum) (24*ps.length)
      (ps.map Phase.lower).sum (ps.map Phase.upper).sum := by
  induction ps generalizing es s with
  | nil => rw [rounds] at w; cases w; exact ⟨0,by simp,by simp,rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [rounds] at w
    obtain ⟨_,_,_,rfl,wa,wb⟩ := splitBind w
    have result := (internal_shape h.1 wa).1.add (ih h.2 wb)
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [show 194*(ps.length+1) + 96*(p.n+(ps.map Phase.n).sum) =
      (194+96*p.n) + (194*ps.length + 96*(ps.map Phase.n).sum) by omega,
      show 24*(ps.length+1) = 24 + 24*ps.length by omega]
    exact result

theorem verify_shape {scheme : Scheme} {point : List Elem} {r : Result}
    (w : Walk t (verify scheme point r) es ()) :
    Extent es (834 + scheme.monomials*6 + 96*scheme.queries) 120
      (scheme.phases.map Phase.lower).sum (scheme.phases.map Phase.upper).sum := by
  obtain ⟨guard,w0⟩ := splitGuard w
  obtain ⟨count,sizes,_⟩ := of_decide_eq_true guard
  simp only [Scheme.phases,List.all_append,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true] at sizes
  obtain ⟨_,_,_,rfl,w1,w2⟩ := splitBind w0
  have result := (rounds_shape sizes.1 w1).add (finish_shape sizes.2 w2)
  rw [count] at result
  simp only [Scheme.queries,Scheme.phases,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [show 834+scheme.monomials*6+96*((scheme.inner.map Phase.n).sum+scheme.last.n) =
      194*4+96*(scheme.inner.map Phase.n).sum+(58+scheme.monomials*6+96*scheme.last.n) by omega]
  exact result

theorem unified_extent {point : List Elem} {r : Result} (w : Walk t (verify unified point r) es ()) :
    Extent es 24210 120 270 3792 := verify_shape w

theorem blake_extent {point : List Elem} {r : Result} (w : Walk t (verify blake point r) es ()) :
    Extent es 23802 120 0 3318 := verify_shape w

#print axioms scan_shape
#print axioms samples_shape
#print axioms verify_shape
#print axioms unified_extent
#print axioms blake_extent
end RetainedEpilogue.Unified.Whir.Later
