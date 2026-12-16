import NativeFinalizedAdapter

/-! SYSCOIN. One iteration of Server's check_at in the 5757 v33.2 profile.
Successful view results are represented by their canonical ABI bytes.
The selected header and provider observations are explicit inputs. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

namespace V33.NativeRoute.Finalized
open V33.Guest (Buf keccak key Batch outputStatement receiptId)
open NativeChain.Boundary (Hash typed)

abbrev Address := BitVec 160

structure Deployment where
  diamond : Address
  adapter : Address

structure Provider where
  view : View → Address → Buf → Option Buf
  code : View → Address → Option Buf

def runtimeDigest : Buf :=
  word 0x08e90c883c0d7373c0163dc53fa23b3f547da13a0d1baf92b13bd57d989f28ae

def codeOK (digest : Buf) : Option Buf → Bool
  | none => false
  | some code => !code.isEmpty && List.ofFn (keccak code) == digest

theorem code_iff (digest : Buf) (seen : Option Buf) :
    codeOK digest seen = true ↔
    ∃ code, seen = some code ∧ code ≠ [] ∧ List.ofFn (keccak code) = digest := by
  cases seen with
  | none => simp [codeOK]
  | some code => simp [codeOK]

def preflight (r : Provider) (a : Deployment) (v : View) : Bool :=
  r.view v a.diamond (method "getChainId()") == some (word 5757) &&
  r.view v a.diamond (method "getVerifier()") == some (word a.adapter.toNat) &&
  codeOK runtimeDigest (r.code v a.adapter) &&
  r.view v a.adapter (method "verificationKeyHash()") == some expectedVK

def Configured (r : Provider) (a : Deployment) (v : View) : Prop :=
  r.view v a.diamond [0x34,0x08,0xe4,0x70] = some (word 5757) ∧
  r.view v a.diamond [0x46,0x65,0x7f,0xe9] = some (word a.adapter.toNat) ∧
  (∃ code, r.code v a.adapter = some code ∧ code ≠ [] ∧
    List.ofFn (keccak code) = runtimeDigest) ∧
  r.view v a.adapter [0x9e,0x89,0x45,0xd2] = some expectedVK

theorem preflight_iff (r : Provider) (a : Deployment) (v : View) :
    preflight r a v = true ↔ Configured r a v := by
  unfold preflight Configured
  rw [chain_method,verifier_method,vk_method]
  simp only [Bool.and_eq_true,beq_iff_eq,code_iff,and_assoc]

/-- The last call uses the modeled matching adapter. Its execution is at
selected c. The parent of a later transaction may be a different view. -/
def checkAt (r : Provider) (a : Deployment) (db : Index) (c : Context) (s : Hash) :
    Option Bool :=
  if preflight r a (selected c) then result keccak db (selected c) c.active key (direct s)
  else none

theorem checked (r : Provider) (a : Deployment) (db : Index) (c : Context) (s : Hash) :
    checkAt r a db c s = some true ↔
    Configured r a (selected c) ∧ verify keccak db (selected c) c.active key [uint s] [] := by
  rw [checkAt,← preflight_iff]
  split
  · rename_i h
    rw [success]
    exact (and_iff_right h).symm
  · rename_i h
    exact iff_of_false (by simp) (fun p => h p.1)

private theorem cases_echo (db : Index) (v : View) (active : Bool) (q : Hash) :
    (echo db v active q = some true ↔
      q ≠ zero ∧ active = true ∧ readAt db v (typed q) = some true) ∧
    (echo db v active q = some false ↔
      q = zero ∨ (active = true ∧ readAt db v (typed q) = some false)) ∧
    (echo db v active q = none ↔
      q ≠ zero ∧ (active = false ∨ readAt db v (typed q) = none)) := by
  by_cases nz : q = zero
  · rw [nz,zero_result]
    simp
  · rw [nonzero_result db v active nz]
    cases active <;> simp [nz]

/-- All three outcomes are exhaustive. A successful negative call can
wait for finality. A failed check is never reclassified as that result. -/
theorem outcomes (r : Provider) (a : Deployment) (db : Index) (c : Context) (b : Batch) :
    let atView := Configured r a (selected c)
    let seen := readAt db (selected c) (typed (receiptId b))
    let call := checkAt r a db c (outputStatement b)
    (call = some true ↔ atView ∧ receiptId b ≠ zero ∧ c.active = true ∧ seen = some true) ∧
    (call = some false ↔ atView ∧ (receiptId b = zero ∨ (c.active = true ∧ seen = some false))) ∧
    (call = none ↔ ¬ atView ∨ (receiptId b ≠ zero ∧ (c.active = false ∨ seen = none))) := by
  dsimp only
  rw [checkAt,← preflight_iff]
  split
  · rename_i ok
    rw [exact_result]
    simp only [ok,true_and,not_true_eq_false,false_or]
    exact cases_echo db (selected c) c.active (receiptId b)
  · rename_i bad
    simp only [bad,false_and,not_false_eq_true,true_or,reduceCtorEq,iff_self,and_self]

theorem ready (r : Provider) (a : Deployment) (db : Index) (c : Context) (b : Batch) :
    checkAt r a db c (outputStatement b) = some true ↔
    Configured r a (selected c) ∧ receiptId b ≠ zero ∧ c.active = true ∧
      readAt db (selected c) (typed (receiptId b)) = some true := (outcomes r a db c b).1

#print axioms code_iff
#print axioms preflight_iff
#print axioms checked
#print axioms outcomes
#print axioms ready
end V33.NativeRoute.Finalized
