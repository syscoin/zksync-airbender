import NativeStreamAudit
import NativeLookupHash
import NativeMemoryStream

/-!
SYSCOIN. Read the shared table at one fixed function. The deterministic
equalities below apply at each recorded visit. They do not identify
the distribution of BLAKE2s with the uniform table in shared_140.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
namespace Ledger.NativeAdaptiveOracle.Blocks
open NativeSampler.DrawLayout
open NativeMemoryTrials (Draw space)
open QueryOracle FreshTrials NativeAttempts
open RetainedEpilogue.Unified
open NC4.Sidecar (Words)
open scoped Classical
attribute [local irreducible] draws space NativeSampler.limit Statement.hash

/-- The same word list gives the same digest regardless of its role. -/
def pin (e : Nat) (H : Hash) : Table e := fun k => H (Paired.unpack k)

theorem pinned (e : Nat) (H : Hash) (s : Digest) (n : Nonce) :
    stream (Paired.tableHash (pin e H)) s n = stream H s n := by
  have read (xs : List Word) (small : xs.length ≤ e+10) :
      Paired.tableHash (pin e H) xs = H xs := by
    rw [Paired.tableHash,dite_eq_left small,pin,Paired.recover]
  funext k
  induction k with
  | zero =>
    rw [(recurrence _ _ _ 0).1,(recurrence H _ _ 0).1,read _ (by simp [input])]
  | succ k ih =>
    rw [(recurrence _ _ _ k).2,(recurrence H _ _ k).2,ih,read _ (by simp)]

variable {J : Type} {req : J → Request} {test : J → Action space}
    {ask : Strategy J (Reply Draw)} {q e : Nat} {z : J → Raw} {j : J} {x : Reply Draw}

def blakeLog (req : J → Request) (test : J → Action space) (ask : Strategy J (Reply Draw))
    (q e : Nat) (z : J → Raw) :=
  run req (modeOf ∘ test) ask q (pin e Statement.hash) z

theorem visit (mem : (j,x) ∈ blakeLog req test ask q e z) :
    (reply (modeOf (test j))
      (observe (modeOf (test j)) (req j) (pin e Statement.hash) (z j))).val = x := by
  let a := fun k => (reply (modeOf (test k))
    (observe (modeOf (test k)) (req k) (pin e Statement.hash) (z k))).val
  exact Procedure.recorded ask a q [] (by simp [Procedure.records]) (j,x) mem

variable {lo hi : NC4.Sidecar.Word} {hdr : Words}

theorem lookup_visit {b : Batch} (mem : (j,x) ∈ blakeLog req test ask q e z)
    (tag : modeOf (test j) = false)
    (root : req j = (Statement.digest (NativeLookupHash.seed b hdr),Statement.nonce lo hi))
    (nonce : b.nonce = [lo,hi]) : x = NativeLookupHash.reply b hdr x.2 := by
  have first := visit mem
  rw [tag,root] at first
  have fields := observed_lookup (req j) (pin e Statement.hash) (z j)
  rw [root] at fields
  dsimp only at fields
  rw [first,pinned] at fields
  have same := (NativeLookupStream.matches_iff _ _ _ _).mp (NativeLookupHash.same hdr nonce x.2)
  exact Prod.ext (fields.trans same.symm) rfl

theorem memory_visit {s : Seed} (mem : (j,x) ∈ blakeLog req test ask q e z)
    (tag : modeOf (test j) = true)
    (root : req j = (Statement.digest s,Statement.nonce lo hi)) :
    x = NativeMemoryStream.reply x.1 s lo hi := by
  have first := visit mem
  rw [tag] at first
  have fields := observed_memory (req j) (pin e Statement.hash) (z j)
  rw [first,root] at fields
  simp only [pinned] at fields
  rw [NativeMemoryStream.reply,NativeMemoryStream.batch_eq]
  exact Prod.ext rfl fields

theorem memory_rows {s : Seed} {t : NativeSampler.Memory.Trace}
    (checked : Audit.checkedRows test (blakeLog req test ask q e z))
    (mem : (j,x) ∈ blakeLog req test ask q e z) (chosen : test j = NativeMemoryTrials.action t)
    (root : req j = (Statement.digest s,Statement.nonce lo hi))
    (ok : Statement.challengeOK hdr s lo hi) (eq : NativeMemoryStream.equalProducts hdr t) :
    t.reads = t.writes := by
  have link := memory_visit mem (by rw [chosen]; rfl) root
  have picked : (j,NativeMemoryStream.reply x.1 s lo hi) ∈ blakeLog req test ask q e z :=
    (congrArg (fun a => (j,a)) link) ▸ mem
  exact NativeMemoryStream.recorded checked picked chosen ok eq

#print axioms pinned
#print axioms visit
#print axioms lookup_visit
#print axioms memory_visit
#print axioms memory_rows
end Ledger.NativeAdaptiveOracle.Blocks
end
