import NativeWhirDraw

/-! SYSCOIN. First WHIR sumcheck and commitment sequence. The initial
claim comes from exactly the 106 oracle columns of the captured GKR
output. No callback log enters the preamble. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace RetainedEpilogue.Unified.Whir
open NC4.Sidecar
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext
open RetainedEpilogue.Counted (explicit_stream)

variable {A : Type} {t : Cache} {es : List Event} {out : A} {h : Hashes}

def powers (gamma : Elem) (n : Nat) : List Elem :=
  (List.range n).mapM (m := StateM Elem) (fun _ => do
    let p ← MonadState.get
    MonadState.set (mul p gamma)
    return p) |>.run' one

def firstClaim (o : Gkr.Output) : Elem :=
  dot (powers o.batch cfg.cols) (o.claims.take cfg.cols)

theorem dot_valid (xs ys : List Elem) : Coef.valid (dot xs ys) := by
  have aux (xs : List (Elem × Elem)) (e : Elem) (he : Coef.valid e) :
      Coef.valid (xs.foldl (fun (a : Elem) (b : Elem × Elem) => add a (mul b.1 b.2)) e).raw := by
    induction xs generalizing e with
    | nil => exact he
    | cons _ _ ih => exact ih _ (add_valid _ _)
  unfold dot
  apply aux
  rw [zero,packed_raw]
  intro i
  exact Nat.zero_lt_succ _

theorem claim_valid (o : Gkr.Output) : Coef.valid (firstClaim o) := dot_valid _ _

def omitted (o : Gkr.Output) (xs : Words) : Tail :=
  Coef.tail2 (firstClaim o) (get xs 0) (get xs 1)

def roundOK (o : Gkr.Output) (xs : Words) :=
  let a := get xs 0
  let b := get xs 1
  equal (add a (add (add a b) (packed (omitted o xs)))) (firstClaim o)

theorem omitted_unique {o : Gkr.Output} {xs : Words} (ok : xs.all canonical = true) :
    Coef.valid (omitted o xs) ∧
    ∀ d, Coef.valid d → (omitted o xs = d ↔
      Coef.add (get xs 0) (Coef.add (Coef.add (get xs 0) (get xs 1)) d) = firstClaim o) := by
  exact ⟨Coef.valid2 (claim_valid o) (Gkr.valid_get ok) (Gkr.valid_get ok),
    fun d hd => Coef.implicit_iff _ _ _ d (claim_valid o)
      (Gkr.valid_get ok) (Gkr.valid_get ok) hd⟩

def work (bits : Nat) (s : Seed) := decide ((s 0).toNat ≤ (2^32-1) >>> bits)

def foldSeed (h : Hashes) (o : Gkr.Output) (xs nonce : Words) :=
  Gkr.proofSeed h (h.chain o.seed (xs ++ List.ofFn (omitted o xs))) nonce

def afterPow (s : Seed) := get (((List.ofFn s).drop 1).map reduceRaw) 0

structure Input where
  coeff : Words
  nonce : Words
  cap : Words
  oodNonce : Words
  value : Words
  queryNonce : Words

def Input.shape (x : Input) := x.coeff.length = 12 ∧ x.coeff.all canonical = true ∧
  x.nonce.length = 2 ∧ x.cap.length = 128 ∧ x.oodNonce.length = 2 ∧
  x.value.length = 6 ∧ x.value.all canonical = true ∧ x.queryNonce.length = 2

def Input.events (x : Input) (o : Gkr.Output) :=
  x.coeff.map Event.explicit ++ Event.inferred (omitted o x.coeff) ::
  (x.nonce ++ x.cap ++ x.oodNonce ++ x.value ++ x.queryNonce).map Event.explicit

def Input.alphaSeed (x : Input) (h : Hashes) (o : Gkr.Output) :=
  foldSeed h o x.coeff x.nonce
def Input.oodSeed (x : Input) (h : Hashes) (o : Gkr.Output) :=
  Gkr.proofSeed h (h.chain (x.alphaSeed h o) x.cap) x.oodNonce
def Input.querySeed (x : Input) (h : Hashes) (o : Gkr.Output) :=
  Gkr.proofSeed h (h.chain (x.oodSeed h o) x.value) x.queryNonce

structure Guards (h : Hashes) (o : Gkr.Output) (x : Input) : Prop where
  polynomial : roundOK o x.coeff = true
  fold : work cfg.foldBits (x.alphaSeed h o) = true
  ood : work cfg.oodBits (x.oodSeed h o) = true
  query : work cfg.queryBits (x.querySeed h o) = true

def preamble (h : Hashes) (o : Gkr.Output) (k : Input → Plan A) : Plan A :=
  readFields ((cfg.coeffs-1) * dims.degree) fun xs =>
  .infer (omitted o xs) <|
  requireOK (roundOK o xs) <|
  readN 2 fun nonce =>
  let fold := foldSeed h o xs nonce
  requireOK (work cfg.foldBits fold) <|
  readN cfg.capWords fun cap =>
  readN 2 fun oodNonce =>
  let ood := Gkr.proofSeed h (h.chain fold cap) oodNonce
  requireOK (work cfg.oodBits ood) <|
  readFields (cfg.samples*dims.degree) fun vals =>
  readN 2 fun queryNonce =>
  let q := Gkr.proofSeed h (h.chain ood vals) queryNonce
  requireOK (work cfg.queryBits q) <|
  k ⟨xs,nonce,cap,oodNonce,vals,queryNonce⟩

theorem preamble_iff {o : Gkr.Output} {k : Input → Plan A} :
    Walk t (preamble h o k) es out ↔
    ∃ (x : Input), ∃ tail, x.shape ∧ Guards h o x ∧ es = x.events o ++ tail ∧
      Walk t (k x) tail out := by
  constructor
  · intro w
    obtain ⟨xs,_,lc,cc,rfl,w0⟩ := fields_iff.mp w
    cases w0 with
    | inferred next =>
      obtain ⟨poly,w1⟩ := splitGuard next
      obtain ⟨nonce,_,ln,rfl,w2⟩ := splitRead w1
      obtain ⟨fold,w3⟩ := splitGuard w2
      obtain ⟨cap,_,lca,rfl,w4⟩ := splitRead w3
      obtain ⟨oodNonce,_,lo,rfl,w5⟩ := splitRead w4
      obtain ⟨ood,w6⟩ := splitGuard w5
      obtain ⟨vals,_,lv,cv,rfl,w7⟩ := fields_iff.mp w6
      obtain ⟨qn,tail,lq,rfl,w8⟩ := splitRead w7
      obtain ⟨q,w9⟩ := splitGuard w8
      exact ⟨⟨xs,nonce,cap,oodNonce,vals,qn⟩,tail,⟨lc,cc,ln,lca,lo,lv,cv,lq⟩,⟨poly,fold,ood,q⟩,
        by simp only [Input.events,List.map_append,List.append_assoc,List.cons_append],w9⟩
  · rintro ⟨x,tail,⟨lc,cc,ln,lca,lo,lv,cv,lq⟩,ok,rfl,w⟩
    simp only [Input.events,List.map_append,List.append_assoc,List.cons_append]
    refine fields_iff.mpr ⟨x.coeff,_,lc,cc,rfl,.inferred ?_⟩
    rw [requireOK,ite_eq_left ok.polynomial]
    refine read_iff.mpr ⟨x.nonce,_,ln,rfl,?_⟩
    dsimp only
    rw [requireOK,ite_eq_left]
    case hc => exact ok.fold
    refine read_iff.mpr ⟨x.cap,_,lca,rfl,read_iff.mpr ⟨x.oodNonce,_,lo,rfl,?_⟩⟩
    rw [requireOK,ite_eq_left]
    case hc => exact ok.ood
    refine fields_iff.mpr ⟨x.value,_,lv,cv,rfl,read_iff.mpr ⟨x.queryNonce,_,lq,rfl,?_⟩⟩
    rw [requireOK,ite_eq_left]
    case hc => exact ok.query
    exact w

theorem span {x : Input} (sh : x.shape) (o : Gkr.Output) :
    (stream true (x.events o)).length = 158 ∧
    (stream false (x.events o)).length = 152 := by
  obtain ⟨a,_,b,c,d,e,_,f⟩ := sh
  have after : ∀ enc,
      (stream enc ((x.nonce ++ x.cap ++ x.oodNonce ++ x.value ++ x.queryNonce).map
        Event.explicit)).length = 140 := by
    intro enc
    rw [explicit_stream]
    simp only [List.length_append,b,c,d,e,f]
  have main (enc : Bool) : (stream enc (x.events o)).length =
      12 + ((Event.source enc (.inferred (omitted o x.coeff))).length + 140) := by
    rw [Input.events,stream_cat,List.length_append,explicit_stream,a]
    rw [stream,List.flatMap_cons,List.length_append]
    exact congrArg _ (congrArg _ (after enc))
  rw [main true,main false]
  simp [Event.source,Event.all,Event.kept]

#print axioms claim_valid
#print axioms omitted_unique
#print axioms preamble_iff
#print axioms span
end RetainedEpilogue.Unified.Whir
