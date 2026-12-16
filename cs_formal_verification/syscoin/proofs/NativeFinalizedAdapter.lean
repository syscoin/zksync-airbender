import NativeFinalizedABI

/-! SYSCOIN. Distinguish a negative verifier response from an unsuccessful
eth_call. A failed paired metadata lookup can produce empty bytes inside
the precompile, but the RPC context checks the latched error before returning.
Only the active header-aware route is represented here. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace V33.NativeRoute.Finalized
open NativeChain.Boundary (Hash Keccak typed ofFn_eq)
open V33.Guest (Buf)

structure Metadata where
  bytes : Buf
  failed : Bool

def metadata (q : Hash) : Option Bool → Metadata
  | none => ⟨[],true⟩
  | some false => ⟨[],false⟩
  | some true => ⟨List.ofFn q,false⟩

def output (r : Metadata) := if r.bytes.isEmpty then List.ofFn zero else r.bytes

def rpcRead (db : Index) (v : View) (active : Bool) (q : Hash) : Option Buf :=
  if active then
    let r := metadata q (readAt db v (typed q))
    let out := output r
    if r.failed then none else some out
  else none

theorem empty_cases (q : Hash) :
    output (metadata q none) = output (metadata q (some false)) ∧
    (metadata q none).failed = true ∧ (metadata q (some false)).failed = false :=
  ⟨rfl,rfl,rfl⟩

theorem rpc_eq (db : Index) (v : View) (active : Bool) (q : Hash) :
    rpcRead db v active q =
      invoke db v active 0x67 (method "receipt(bytes32)" ++ List.ofFn q) := by
  rw [selector_arg]
  cases active with
  | false => simp [rpcRead,invoke]
  | true =>
    rw [response,rpcRead]
    cases readAt db v (typed q) with
    | none => rfl
    | some b => cases b <;> rfl

def echo (db : Index) (v : View) (active : Bool) (q : Hash) : Option Bool :=
  if List.ofFn q == List.ofFn zero then some false else
  (rpcRead db v active q).map fun bytes => bytes == List.ofFn q

theorem zero_result (db : Index) (v : View) (active : Bool) :
    echo db v active zero = some false := by simp [echo]

theorem nonzero_result (db : Index) (v : View) (active : Bool) {q : Hash}
    (nz : q ≠ zero) :
    echo db v active q = if active then readAt db v (typed q) else none := by
  have diff : List.ofFn q ≠ List.ofFn zero := fun e => nz (ofFn_eq e)
  unfold echo
  rw [beq_eq_false_iff_ne.mpr diff,rpc_eq,selector_arg]
  cases active with
  | false => simp [invoke]
  | true =>
    rw [response]
    cases readAt db v (typed q) with
    | none => rfl
    | some b =>
      cases b
      · simp only [Bool.false_eq_true,↓reduceIte,Option.map_some,beq_eq_false_iff_ne.mpr diff.symm]
      · simp

def arguments (k : Keccak) (db : Index) (v : View) (active : Bool)
    (identity : Hash) (xs proof : Scalars) : Option Bool :=
  match xs,proof with
  | [s],[] => echo db v active (k (abiWords identity s))
  | _,_ => some false

theorem response_iff (k : Keccak) (db : Index) (v : View) (active : Bool)
    (identity : Hash) (xs proof : Scalars) :
    arguments k db v active identity xs proof = some true ↔
    verify k db v active identity xs proof := by
  unfold arguments verify
  split
  · rename_i s
    let q := k (abiWords identity s)
    change echo db v active q = some true ↔
      q ≠ zero ∧ invoke db v active 0x67 (query q) = some (List.ofFn q)
    by_cases nz : q = zero
    · rw [nz,zero_result]
      simp
    · rw [nonzero_result db v active nz,echo_iff db v active q nz]
      cases active <;> simp [nz]
  · simp

def boolWord (b : Bool) := word (if b then 1 else 0)

def parseBool (bs : Buf) : Option Bool :=
  if bs == boolWord true then some true else if bs == boolWord false then some false else none

theorem bool_roundtrip (b : Bool) :
    (boolWord b).length = 32 ∧ parseBool (boolWord b) = some b := by
  have different : boolWord false ≠ boolWord true := by decide +kernel
  constructor
  · exact word_length _
  · cases b <;> simp [parseBool,different]

def contract (k : Keccak) (db : Index) (v : View) (active : Bool)
    (identity : Hash) (bs : Buf) : Option Buf := do
  let (xs,proof) ← decode bs
  (arguments k db v active identity xs proof).map boolWord

def result (k : Keccak) (db : Index) (v : View) (active : Bool)
    (identity : Hash) (bs : Buf) : Option Bool :=
  (contract k db v active identity bs).bind parseBool

private theorem unmap (v : Option Bool) (f : Bool → Buf) (g : Buf → Option Bool)
    (agree : ∀ b, g (f b) = some b) :
    (v.map f).bind g = v := by
  cases v with
  | none => rfl
  | some b => exact agree b

theorem canonical (k : Keccak) (db : Index) (v : View) (active : Bool)
    (identity : Hash) {bs : Buf} {xs proof : Scalars}
    (ok : decode bs = some (xs,proof)) :
    result k db v active identity bs = arguments k db v active identity xs proof := by
  unfold result contract
  rw [ok]
  exact unmap (arguments k db v active identity xs proof) boolWord parseBool
    (fun b => (bool_roundtrip b).2)

theorem malformed (k : Keccak) (db : Index) (v : View) (active : Bool)
    (identity : Hash) {bs : Buf} (bad : decode bs = none) :
    result k db v active identity bs = none := by
  rw [result,contract,bad]
  rfl

theorem shape_refused (k : Keccak) (db : Index) (v : View) (active : Bool)
    (identity : Hash) {xs proof : Scalars} (size : fits xs proof)
    (wrong : xs.length ≠ 1 ∨ proof ≠ []) :
    result k db v active identity (encode xs proof) = some false := by
  rw [canonical k db v active identity (decode_iff.mpr ⟨size,rfl⟩)]
  unfold arguments
  split
  · simp at wrong
  · rfl

theorem exact_result (k : Keccak) (db : Index) (v : View) (active : Bool) (i s : Hash) :
    result k db v active i (direct s) = echo db v active (k (List.ofFn i ++ List.ofFn s)) := by
  rw [canonical _ _ _ _ _ (direct_shape s).2.2,arguments,abiWords,uint_bytes]

theorem success (k : Keccak) (db : Index) (v : View) (active : Bool) (i s : Hash) :
    result k db v active i (direct s) = some true ↔ verify k db v active i [uint s] [] := by
  rw [canonical _ _ _ _ _ (direct_shape s).2.2,response_iff]

#print axioms empty_cases
#print axioms rpc_eq
#print axioms zero_result
#print axioms nonzero_result
#print axioms response_iff
#print axioms bool_roundtrip
#print axioms canonical
#print axioms malformed
#print axioms shape_refused
#print axioms exact_result
#print axioms success
end V33.NativeRoute.Finalized
