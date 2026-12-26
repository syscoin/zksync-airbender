import NativeLaterDraw

/-! SYSCOIN. The four internal rounds and the final Blake round ask
for cached siblings while the final unified round uses plain paths.
None of their depths can hit the pinned setup cache. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace RetainedEpilogue.Unified.Whir.Later
open NC4.Sidecar (Word Words Event Plan Walk Digest stream)
open NC4.Sidecar.Setup (Cache sibling)
open NC4.Sidecar.Stack (Item Action checkDuplicate decideLevel decode)
open RetainedEpilogue.Counted (explicit_stream)
open RetainedEpilogue.Unified.Ext

def request (p : Phase) (cap : Words) (i l : Nat) (k : Words → Plan Saved) :=
  if p.multi then NC4.Sidecar.Path.request ⟨cap,p.depth,l,(i >>> l) ^^^ 1⟩ k
  else readN 8 k

def action (p : Phase) (i j l : Nat) (stack : List Item) : Action :=
  if p.multi then decideLevel i j l stack else .ask

def capacity (p : Phase) := if p.oodBits = 0 then p.depth else 18

def rise (p : Phase) (cap : Words) (i j : Nat) :
    Nat → Nat → List Item → Seed → Plan Saved
  | 0, _, s, d =>
    if List.ofFn d = (cap.drop ((i >>> p.depth) * 8)).take 8 then .done ⟨s,none⟩
    else .reject
  | n+1, l, s, d =>
    match action p i j l s with
    | .reuse left rest => rise p cap i j n (l+1) rest (joinHash left d)
    | .defer => if s.length < capacity p then .done ⟨⟨l,d.get⟩::s,none⟩ else .reject
    | .ask => request p cap i l fun w =>
        let other := decode w
        rise p cap i j n (l+1) s
          (if (i >>> l) &&& 1 = 1 then joinHash other d else joinHash d other)

def path (p : Phase) (cap : Words) (i j : Nat) (prev : Option Nat) (s : Saved) (ws : Words) :=
  let d := Blake.hashes.hash ws
  requireOK (!p.multi || checkDuplicate i prev s.held d.get) <|
  if p.multi && j == i then .done ⟨s.stack,some d.get⟩
  else rise p cap i j p.depth 0 s.stack d

def leaf (p : Phase) (cap : Words) (i j : Nat) (prev : Option Nat) (s : Saved) : Plan Leaf :=
  readFields 96 fun ws => bind (path p cap i j prev s ws) fun after => .done ⟨after,ws⟩

variable {t : Cache} {p : Phase} {es : List Event} {cap : Words} {i j n l : Nat}
  {s y : Saved} {prev : Option Nat} {d : Seed} {xs : List Item} {x : Leaf} {ws : Words}

theorem unavailable (dep : p.depth ≠ 21) (t : Cache) (cap : Words) (i l : Nat) :
    sibling t ⟨cap,p.depth,l,(i >>> l) ^^^ 1⟩ = none := by
  rw [sibling,ite_eq_right]
  exact fun h => dep h.1

theorem request_width {k : Words → Plan Saved} (dep : p.depth ≠ 21)
    (w : Walk t (request p cap i l k) es y) :
    ∃ ws tail, ws.length = 8 ∧ Walk t (k ws) tail y ∧
      ∀ enc, stream enc es = ws ++ stream enc tail := by
  unfold request at w
  split at w
  · cases w with
    | cached next =>
      rw [unavailable dep] at next ⊢
      rw [NC4.Sidecar.Path.follow,path_read] at next
      obtain ⟨a,b,la,rfl,last⟩ := splitRead next
      refine ⟨a,b,la,last,?_⟩
      intro enc
      have skip (q : NC4.Sidecar.Setup.Query) (rest : List Event) :
          stream enc (.cached q none::rest) = stream enc rest := by cases enc <;> rfl
      rw [skip,stream_cat,explicit_stream]
  · obtain ⟨a,b,la,rfl,last⟩ := splitRead w
    exact ⟨a,b,la,last,fun _ => by rw [stream_cat,explicit_stream]⟩

def Span (p : Phase) (es : List Event) (n : Nat) : Prop :=
  stream true es = stream false es ∧
  ∃ k, (stream false es).length = 8*k ∧ k ≤ n ∧ (p.multi = false → k = n)

theorem rise_width (dep : p.depth ≠ 21) (w : Walk t (rise p cap i j n l xs d) es y) :
    Span p es n := by
  induction n generalizing l xs d es with
  | zero =>
    rw [rise] at w
    split at w
    · cases w; exact ⟨rfl,0,rfl,by omega,fun _ => rfl⟩
    · cases w
  | succ n ih =>
    rw [rise] at w
    cases ha : action p i j l xs with
    | reuse left rest =>
      simp only [ha] at w
      obtain ⟨e,k,lk,le,_⟩ := ih w
      exact ⟨e,k,lk,by omega,fun off => by simp [action,off] at ha⟩
    | defer =>
      simp only [ha] at w
      split at w
      · cases w; exact ⟨rfl,0,rfl,by omega,fun off => by simp [action,off] at ha⟩
      · cases w
    | ask =>
      simp only [ha] at w
      obtain ⟨a,b,lw,next,h⟩ := request_width dep w
      obtain ⟨e,k,lk,le,off⟩ := ih next
      exact ⟨by rw [h,h,e],k+1,by rw [h,List.length_append,lw,lk];omega,by omega,
        fun f => by rw [off f]⟩

theorem path_width (dep : p.depth ≠ 21) (w : Walk t (path p cap i j prev s ws) es y) :
    Span p es p.depth := by
  unfold path at w
  obtain ⟨_,last⟩ := splitGuard w
  split at last
  · rename_i h
    cases last
    exact ⟨rfl,0,rfl,by omega,fun off => by simp [off] at h⟩
  · exact rise_width dep last

theorem leaf_shape (dep : p.depth ≠ 21) (w : Walk t (leaf p cap i j prev s) es x) :
    x.data.length = 96 ∧ x.data.all canonical = true ∧
    ∃ tail, es = x.data.map Event.explicit ++ tail ∧
      Walk t (path p cap i j prev s x.data) tail x.saved ∧ Span p tail p.depth := by
  obtain ⟨a,tail,la,ca,rfl,w0⟩ := fields_iff.mp w
  obtain ⟨b,u,v,rfl,wb,last⟩ := splitBind w0
  cases last
  exact ⟨la,ca,u,by rw [List.append_nil],wb,path_width dep wb⟩

#print axioms unavailable
#print axioms request_width
#print axioms rise_width
#print axioms leaf_shape
end RetainedEpilogue.Unified.Whir.Later
