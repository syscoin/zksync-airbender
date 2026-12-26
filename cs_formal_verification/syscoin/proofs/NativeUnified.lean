import NativeUnifiedSource
import NativeEntry

/-! SYSCOIN. Value semantics for the first calls in the native140 standard
unified machine. The arithmetic after the initial 160 evaluations, the
later proofs and the two BLAKE functions are parameters. In particular
nothing assumes that the callback represents a valid VM execution. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified

open NC4.Sidecar (Word Words Plan Walk Event stream run run_complete)
open NC4.Sidecar.Setup (Cache)
open NativeChain NativeChain.Boundary Counted
variable {A B : Type} {t : Cache}

structure Seed where
  words : Array Word

def Seed.get (s : Seed) (i : Fin 8) : Word := s.words[i.val]?.getD 0

instance : CoeFun Seed (fun _ => Fin 8 → Word) := ⟨Seed.get⟩

/-- Ordinary Blake2s H and BLAKE2s commitment in which the supplied seed is
the chaining value. This is deliberately not H(seed ++ data). -/
structure Hashes where
  hash : Words → Seed
  chain : Seed → Words → Seed

def prime : Nat := 2013265921

def subOnce (n : Nat) : Nat := if prime ≤ n then n - prime else n

def reduceRaw (w : Word) : Word :=
  BitVec.ofNat 32 (subOnce (subOnce w.toNat))

theorem reduce_raw (w : Word) :
    (reduceRaw w).toNat = w.toNat % prime ∧
    (reduceRaw w = w ↔ w.toNat < prime) := by
  have lt := w.isLt
  unfold reduceRaw subOnce prime
  rw [BitVec.toNat_ofNat,← BitVec.toNat_inj,BitVec.toNat_ofNat]
  split <;> try split
  all_goals omega

/-- The final validity condition checked by the native field reader. -/
def canonical (w : Word) := decide (w.toNat < prime)

theorem canonical_iff (w : Word) :
    canonical w = true ↔ reduceRaw w = w := by
  simp only [canonical,decide_eq_true_eq,(reduce_raw w).2]

/-- The owner of the first four parts of this structure is the component
reader. None of these words are supplied by the subsequent arithmetic. -/
structure Initial where
  tops : Words
  setup : Words
  memory : Words
  witness : Words
  deriving DecidableEq, Repr

def Initial.reads (p : Initial) := p.tops ++ p.setup ++ p.memory ++ p.witness

def externalWords (h : Words) := (h.drop 227).take externWords

def Initial.message (p : Initial) (h : Words) : Words :=
  p.tops ++ externalWords h ++ p.setup ++ p.memory ++ p.witness

structure Batch where
  init : Initial
  nonce : Words
  evals : Words
  deriving DecidableEq, Repr

def Batch.reads (p : Batch) := p.init.reads ++ p.nonce ++ p.evals

def Batch.powSeed (p : Batch) (hashes : Hashes) (h : Words) :=
  hashes.hash (List.ofFn (hashes.hash (p.init.message h)) ++ p.nonce)

def Batch.powOK (p : Batch) (hashes : Hashes) (h : Words) :=
  decide ((p.powSeed hashes h 0).toNat ≤ (2^32 - 1) >>> dims.lookupBits)

def Batch.afterPow (p : Batch) (hashes : Hashes) (h : Words) :=
  hashes.hash (List.ofFn (p.powSeed hashes h))

/-- Two Ext6 values from the first two draw blocks, skipping the word
already checked for proof of work. The second block is also the seed for
the commitment of the 160 evaluations. -/
def Batch.challenges (p : Batch) (hashes : Hashes) (h : Words) :=
  let joined := List.ofFn (p.powSeed hashes h) ++ List.ofFn (p.afterPow hashes h)
  ((joined.drop 1).take (2 * dims.degree)).map reduceRaw

def Batch.nextSeed (p : Batch) (hashes : Hashes) (h : Words) :=
  hashes.chain (p.afterPow hashes h) p.evals

def Initial.shape (p : Initial) : Prop := p.tops.length = dims.tops ∧
  p.setup.length = setupWords ∧ p.memory.length = memoryWords ∧ p.witness.length = witnessWords

def Batch.shape (p : Batch) : Prop := p.init.shape ∧ p.nonce.length = 2 ∧
  p.evals.length = evalWords ∧ p.evals.all canonical = true

def readInitial (k : Initial → Plan A) : Plan A :=
  readN dims.tops fun tops =>
  readN setupWords fun setup =>
  readN memoryWords fun mem =>
  readN witnessWords fun wit =>
  k ⟨tops,setup,mem,wit⟩

def readFields : Nat → (Words → Plan A) → Plan A
  | 0, k => k []
  | n+1, k => .read canonical fun w => readFields n fun xs => k (w::xs)

/-- Specialization of the native140 generated initial transcript and
verify_gkr up to the first evaluation commitment. -/
def start (hashes : Hashes) (h : Words) (k : Batch → Plan A) : Plan A :=
  readInitial fun p =>
  readN 2 fun nonce =>
  requireOK ((Batch.mk p nonce []).powOK hashes h) <|
  readFields evalWords fun vals => k ⟨p,nonce,vals⟩

theorem read_iff {n : Nat} {k : Words → Plan A} {es : List Event} {out : A} :
    Walk t (readN n k) es out ↔
    ∃ ws tail, ws.length = n ∧ es = ws.map Event.explicit ++ tail ∧ Walk t (k ws) tail out := by
  refine ⟨splitRead,?_⟩
  rintro ⟨ws,tail,rfl,rfl,next⟩
  induction ws generalizing k with
  | nil => exact next
  | cons w ws ih => exact .explicit rfl (ih next)

theorem fields_iff {n : Nat} {k : Words → Plan A} {es : List Event} {out : A} :
    Walk t (readFields n k) es out ↔
    ∃ ws tail, ws.length = n ∧ ws.all canonical = true ∧
      es = ws.map Event.explicit ++ tail ∧ Walk t (k ws) tail out := by
  constructor
  · intro ok
    induction n generalizing k es with
    | zero => exact ⟨[],es,rfl,rfl,rfl,ok⟩
    | succ n ih =>
      rw [readFields] at ok
      cases ok with
      | @explicit _ w _ _ _ valid next =>
        obtain ⟨xs,tail,len,canon,rfl,h⟩ := ih next
        exact ⟨w::xs,tail,congrArg Nat.succ len,by simp [valid,canon],rfl,h⟩
  · rintro ⟨ws,tail,rfl,valid,rfl,next⟩
    induction ws generalizing k with
    | nil => exact next
    | cons w ws ih =>
      rw [List.all_cons,Bool.and_eq_true] at valid
      exact .explicit valid.1 (ih valid.2 next)

theorem initial_iff {k : Initial → Plan A} {es : List Event} {out : A} :
    Walk t (readInitial k) es out ↔
    ∃ (p : Initial), ∃ tail, p.shape ∧ es = p.reads.map Event.explicit ++ tail ∧ Walk t (k p) tail out := by
  unfold readInitial
  constructor
  · intro ok
    obtain ⟨tops,_,lt,rfl,w0⟩ := splitRead ok
    obtain ⟨setup,_,ls,rfl,w1⟩ := splitRead w0
    obtain ⟨mem,_,lm,rfl,w2⟩ := splitRead w1
    obtain ⟨wit,tail,lw,rfl,w3⟩ := splitRead w2
    exact ⟨⟨tops,setup,mem,wit⟩,tail,⟨lt,ls,lm,lw⟩,
      by simp only [Initial.reads,List.map_append,List.append_assoc],w3⟩
  · rintro ⟨⟨tops,setup,mem,wit⟩,tail,⟨lt,ls,lm,lw⟩,rfl,w⟩
    simp only [Initial.reads,List.map_append,List.append_assoc]
    exact read_iff.mpr ⟨tops,_,lt,rfl,read_iff.mpr ⟨setup,_,ls,rfl,
      read_iff.mpr ⟨mem,_,lm,rfl,read_iff.mpr ⟨wit,tail,lw,rfl,w⟩⟩⟩⟩

variable {hashes : Hashes} {h : Words}

theorem start_iff {k : Batch → Plan A} {es : List Event} {out : A} :
    Walk t (start hashes h k) es out ↔
    ∃ (p : Batch), ∃ tail, p.shape ∧ p.powOK hashes h = true ∧
      es = p.reads.map Event.explicit ++ tail ∧ Walk t (k p) tail out := by
  unfold start
  constructor
  · intro ok
    obtain ⟨p,_,shape,rfl,w0⟩ := initial_iff.mp ok
    obtain ⟨nonce,_,ln,rfl,w1⟩ := splitRead w0
    obtain ⟨work,w2⟩ := splitGuard w1
    obtain ⟨vals,tail,lv,cv,rfl,w3⟩ := fields_iff.mp w2
    exact ⟨⟨p,nonce,vals⟩,tail,⟨shape,ln,lv,cv⟩,work,
      by simp only [Batch.reads,List.map_append,List.append_assoc],w3⟩
  · rintro ⟨⟨p,n,v⟩,tail,⟨sh,ln,lv,cv⟩,work,rfl,w⟩
    simp only [Batch.reads,List.map_append,List.append_assoc]
    refine initial_iff.mpr ⟨p,_,sh,rfl,read_iff.mpr ⟨n,_,ln,rfl,?_⟩⟩
    have gate : (Batch.mk p n []).powOK hashes h = true := work
    rw [requireOK,ite_eq_left gate]
    exact fields_iff.mpr ⟨v,tail,lv,cv,rfl,w⟩

#print axioms reduce_raw
#print axioms canonical_iff
#print axioms read_iff
#print axioms fields_iff
#print axioms initial_iff
#print axioms start_iff
end RetainedEpilogue.Unified
