import NativeUnifiedLayers

/-! SYSCOIN. Read and transcript projection of the four main layers.
Final polynomial, cache and virtual-setup equalities are value checks
supplied by the caller. Those checks cannot issue reads or change the
transcript, points or claims. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Gkr

open NC4.Sidecar (Word Words Tail Event Walk Plan stream)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue.Unified.Ext
open RetainedEpilogue.Counted (explicit_stream)
variable {A : Type} {t : Cache} {es : List Event} {out : A} {h : Hashes}

/-- Specialize both checks to the account-independent public header,
top words, challenges and other callback arguments before entry. -/
structure Checks where
  finalStep : Nat → Layer → EndRounds → Words → Bool
  cached : Nat → Layer → Bool

structure Config where
  idx : Nat
  regular : Nat
  extra : Nat
  inputs : Nat
  used : Nat
  deriving DecidableEq

def stages : List Config :=
  [⟨3,16,0,10,10⟩,⟨2,25,0,16,16⟩,⟨1,37,40,25,25⟩,⟨0,111,15,77,72⟩]

def Config.count (c : Config) := (c.regular + c.extra)*6

def totalEvals (cs : List Config) := (cs.map Config.count).sum

/-- Flatten the split evaluation buffers in the order used to construct
the next claim. The five cached claims never enter the layer-0 Horner
polynomial. Their coordinate relations are checked before this step. -/
def placement (i : Nat) : List Nat :=
  match i with
  | 3 => List.range 16
  | 2 => List.range 25
  | 1 => List.range 8 ++ List.range' 37 40 ++ List.range' 8 29
  | _ => [111,112,58,59,113] ++ List.range' 60 7 ++ [114,115] ++
         List.range' 67 24 ++ List.range 58 ++ List.range' 116 10 ++ List.range' 91 20

theorem placement_size :
    (stages.map fun c => (placement c.idx).length) = [16,25,77,126] ∧
    stages.length = 4 ∧ totalEvals stages = 1464 := by decide +kernel

theorem placement_permutation :
    stages.all (fun c =>
      let n := c.regular + c.extra
      let order := placement c.idx
      order.length == n && (List.range n).all order.contains) = true := by decide +kernel

def select (c : Config) (s : Layer) : Layer := {s with claims := s.claims.take c.used}

def finishStage (h : Hashes) (c : Config) (m : EndRounds) (ws : Words) : Layer :=
  let seed := h.chain m.seed ws
  let batch := get ((List.ofFn seed).map reduceRaw) 0
  let claims := (placement c.idx).map (get ws)
  ⟨seed,m.point,claims,batch⟩

def stage (h : Hashes) (g : Checks) (c : Config) (s : Layer) (k : Segment → Plan A) :=
  requireOK (s.point.length == 24 && s.claims.length == c.inputs) <|
  rounds h s.point s.seed (select c s).request fun m =>
  readFields (c.regular*6) fun xs =>
  requireOK (g.finalStep c.idx s m xs) <|
  readFields (c.extra*6) fun ys =>
  let next := finishStage h c m (xs ++ ys)
  requireOK (g.cached c.idx next) <|
  k ⟨next,m.calls⟩

def mainLayers (h : Hashes) (g : Checks) : List Config → Layer → (Segment → Plan A) → Plan A
  | [],s,k => k ⟨s,[]⟩
  | c::cs,s,k => stage h g c s fun head =>
    mainLayers h g cs head.layer fun tail => k ⟨tail.layer,head.calls ++ tail.calls⟩

def rangeProduct (evals : Words) (j : Nat) := (group 16 (evals.drop (6*j))).foldl mul one

def identityOK (evals : Words) (j : Nat) :=
  let pair := (List.range 16).foldl (fun (acc : Elem × Elem) i =>
    let n := get evals (j+i)
    let d := get evals (j+16+i)
    (add (mul acc.1 d) (mul n acc.2),mul acc.2 d)) (zero,one)
  equal pair.1 zero && !(equal pair.2 zero)

def lookupOK (evals : Words) := [32,64,96].all (identityOK evals)

structure Output where
  seed : Seed
  point : List Elem
  claims : List Elem
  batch : Elem
  permRead : Elem
  permWrite : Elem
  itRead : Elem
  itWrite : Elem
  calls : List Request

def proofSeed (h : Hashes) (s : Seed) (nonce : Words) :=
  h.hash (List.ofFn s ++ nonce)

def closeGkr (h : Hashes) (evals : Words) (a b : Segment) (k : Output → Plan A) :=
  readN 2 fun nonce =>
  let endSeed := proofSeed h b.layer.seed nonce
  requireOK (decide ((endSeed 0).toNat ≤ (2^32-1) >>> dims.batchingBits)) <|
  let challenge := get (((List.ofFn endSeed).drop 1).map reduceRaw) 0
  requireOK (lookupOK evals) <|
  k ⟨endSeed,b.layer.point,b.layer.claims,challenge,rangeProduct evals 0,
    rangeProduct evals 16,rangeProduct evals 128,rangeProduct evals 144,a.calls++b.calls⟩

def gkr (h : Hashes) (g : Checks) (seed : Seed) (evals : Words) (k : Output → Plan A) :=
  compression h seed evals fun a =>
  mainLayers h g stages a.layer fun b => closeGkr h evals a b k

variable {c : Config} {s : Layer} {g : Checks} {k : Segment → Plan A}

theorem stage_width (w : Walk t (stage h g c s k) es out) :
    ∃ front tail m, es = front ++ tail ∧ m.calls.length = 24 ∧
      (stream true front).length = 576 + c.count ∧
      (stream false front).length = expense m.calls + c.count ∧
      expense m.calls + 6 ≤ 576 ∧ Walk t (k m) tail out := by
  obtain ⟨guard,w1⟩ := splitGuard w
  rw [Bool.and_eq_true,beq_iff_eq] at guard
  obtain ⟨f,_,m,rfl,count,_,fl,kl,first,next⟩ := rounds_width w1
  obtain ⟨xs,_,lx,_,rfl,w2⟩ := fields_iff.mp next
  obtain ⟨_,w3⟩ := splitGuard w2
  obtain ⟨ys,tail,ly,_,rfl,w4⟩ := fields_iff.mp w3
  obtain ⟨_,after⟩ := splitGuard w4
  have ne : s.point ≠ [] := by intro e; rw [e] at guard; simp at guard
  have save := first_saves (first ne)
  rw [count,guard.1] at save
  refine ⟨f++(xs.map Event.explicit ++ ys.map Event.explicit),tail,
    ⟨finishStage h c m (xs++ys),m.calls⟩,by simp only [List.append_assoc],count.trans guard.1,
    ?_,?_,save,after⟩
  · rw [stream_cat,stream_cat,List.length_append,List.length_append,explicit_stream,explicit_stream,
      fl,guard.1,lx,ly,Config.count]; omega
  · dsimp only
    rw [stream_cat,stream_cat,List.length_append,List.length_append,explicit_stream,explicit_stream,
      kl,lx,ly,Config.count]; omega

theorem main_width {cs : List Config} (w : Walk t (mainLayers h g cs s k) es out) :
    ∃ front tail m, es = front ++ tail ∧ m.calls.length = 24*cs.length ∧
      (stream true front).length = 576*cs.length + totalEvals cs ∧
      (stream false front).length = expense m.calls + totalEvals cs ∧
      expense m.calls + 6*cs.length ≤ 576*cs.length ∧ Walk t (k m) tail out := by
  induction cs generalizing es s k with
  | nil => exact ⟨[],_,⟨s,[]⟩,rfl,rfl,rfl,rfl,Nat.le_refl _,w⟩
  | cons c cs ih =>
    rw [mainLayers] at w
    obtain ⟨f,_,m,rfl,count,fl,kl,bound,next⟩ := stage_width w
    obtain ⟨f',tail,m',rfl,count',fl',kl',bound',after⟩ := ih next
    have te : totalEvals (c::cs) = c.count + totalEvals cs := by simp [totalEvals]
    refine ⟨f ++ f',tail,⟨m'.layer,m.calls++m'.calls⟩,(List.append_assoc ..).symm,?_,?_,?_,?_,after⟩
    · simp only [List.length_append,count,count',List.length_cons]; omega
    · rw [stream_cat,List.length_append,fl,fl',te,List.length_cons]; omega
    · dsimp only
      rw [stream_cat,List.length_append,kl,kl',te,expense_app]; omega
    · dsimp only
      rw [expense_app,List.length_cons]; omega

structure Readout (front : List Event) (output : Output) : Prop where
  calls : output.calls.length = 366
  full : (stream true front).length = 12650
  kept : (stream false front).length = expense output.calls + 3866
  lower : 10454 ≤ (stream false front).length
  upper : (stream false front).length ≤ 12506
  work : (output.seed 0).toNat ≤ 4194303

theorem gkr_width {seed : Seed} {evals : Words} {next : Output → Plan A}
    (w : Walk t (gkr h g seed evals next) es out) :
    ∃ front tail m, es = front ++ tail ∧ Readout front m ∧ lookupOK evals = true ∧
      Walk t (next m) tail out := by
  obtain ⟨f,_,a,rfl,ct,fl,kl,_,bound,w1⟩ := compression_width w
  obtain ⟨f',_,b,rfl,ct',fl',kl',bound',w2⟩ := main_width w1
  rw [placement_size.2.1] at ct' fl' bound'
  rw [placement_size.2.2] at fl' kl'
  obtain ⟨nonce,tail,len,rfl,w3⟩ := splitRead w2
  obtain ⟨pow,w4⟩ := splitGuard w3
  obtain ⟨look,after⟩ := splitGuard w4
  rw [decide_eq_true_eq] at pow
  let seed' := proofSeed h b.layer.seed nonce
  let challenge := get (((List.ofFn seed').drop 1).map reduceRaw) 0
  let m : Output := ⟨seed',b.layer.point,b.layer.claims,challenge,rangeProduct evals 0,
    rangeProduct evals 16,rangeProduct evals 128,rangeProduct evals 144,a.calls++b.calls⟩
  refine ⟨f++(f'++nonce.map Event.explicit),tail,m,by simp only [List.append_assoc],
    ⟨?_,?_,?_,?_,?_,pow⟩,look,after⟩
  · change (a.calls++b.calls).length = 366
    rw [List.length_append,ct,ct']
  · rw [stream_cat,stream_cat,List.length_append,List.length_append,explicit_stream,len,fl,fl']
  · dsimp only [m]
    rw [stream_cat,stream_cat,List.length_append,List.length_append,explicit_stream,len,kl,kl',expense_app]
    omega
  · have lo := (expense_bounds a.calls).1
    have lo' := (expense_bounds b.calls).1
    rw [stream_cat,stream_cat,List.length_append,List.length_append,explicit_stream,len,kl,kl']
    omega
  · rw [stream_cat,stream_cat,List.length_append,List.length_append,explicit_stream,len,kl,kl']
    omega

#print axioms placement_permutation
#print axioms gkr_width
end RetainedEpilogue.Unified.Gkr
