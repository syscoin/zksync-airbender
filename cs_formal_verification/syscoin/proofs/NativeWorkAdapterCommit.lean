import GuestABI
import GuestKeccak
import NativeReceipt
import NativeRoute
import NativeRouteIndex
import NativeRouteHistory
import NativeFinalizedSelectors
import NativeFinalizedABI
import NativeFinalizedRead
import NativeFinalizedImage
import NativeFinalizedPayload
import NativeFinalizedBatch
import NativeWorkFixedExecution
import NativeWorkBudgetProjection
import NativeWorkGuestPublication
import NativeWorkHistoryRead
import NativeWorkGuestInput
import NativeWorkSubmissionBinding
import NativeWorkSourceReadback
import NativeWorkSourceHistory
import NativeWorkSourceLiveIndex
import NativeWorkSourceReads
import NativeWorkSourceDecision
import NativeWorkSourceWire
import NativeWorkReleaseStream
import NativeWorkReleaseBinding
import NativeWorkAdapterSource
import NativeWorkCoreResult
import NativeWorkCoreReceiptControl

/-!
FF09 v33, Lean 4.35.0. PR 1991ff2281131105c7f8952a2c202a675b9cd5bc.
NativeWorkAdapterSource from round103, SHA-256
484f50c44d106054f8f5ac273d8516486bf143c5988931930ac8a0282d4f7855.
NativeWorkCoreResult and NativeWorkCoreReceiptControl from round103,
SHA-256 in that order
e8d26bca2cd0c5e5b509c638b8c41d231a9535e16359ec93b9215f6188d39a20
afe406b71185428c175c2384704bc0363d1ac07101b85b23fa3a797dd4855567.
Era 03ddca0860f8f40ffb3d527ec829ecce1b23354f, tree
1300097f02149a02e83c0c844f5792e0ba9216e2.

Direct 5757, ordinary fresh OS diamond, batch one. Project a successful
initialization into the slots read by Committer and Executor. Decode a
separate singleton commit, compute the output and modern record, perform
the mapping and counter writes, then compare with the independent proof
sender. No equality between digests is inverted. The chain, readback
and callback evidence of first_wire_post is still required.

The functions are source projections. External file and authorization
observations are named below. No inference of compiled behavior, code
provenance, transaction inclusion, no-interference or worker execution.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.AdapterCommit

open NativeChain.Boundary (Hash)
open V33.Guest (Buf Batch be keccak key receiptId outputStatement)
open V33.NativeRoute (Index Context uint uint_bytes zero selected prior)
open V33.NativeRoute.Finalized (Address Scalar Scalars Stored Pending word scalar body
  wide widen fields packedOutput intoStored method readMany many_iff runtime
  proveCall direct boolWord)
open AdapterSource (Info ofStored readInfo read_stored InitReads Registration
  direct5757 direct_fields osRecord releaseRoot releaseZero genesisInfo genesis_digest
  registration registration_release Reply access access_iff firstReads first_ready_iff
  first_wire_post after site evaluate observed packed post normal_execution ready)
open FixedExecution (Bound Engine)
open GuestPublication (Command)
open BudgetProjection (Evidence)
open SubmissionBinding (atHistory)
open SourceLiveIndex (Capture)
open SourceReads (Calls Observations)

attribute [local irreducible] V33.Guest.keccak V33.Pinned.digest
  V33.NativeRoute.Release.output V33.NativeRoute.Finalized.runtime
  ReleaseStream.check ReleaseStream.readWire GuestPublication.replay
  GuestPublication.publication ReleaseReadback.model

/-! ## Genesis upgrade and active version

ChainTypeManagerBase.sol 222-228,480-481,622-638,675-684,766-768.
Admin.sol 573-589 and L1GenesisUpgrade.sol 45-121. Inputs are the
two actual deployment byte strings and the bridgehub's deployer.
The additional bytes include the chain-specific deployment data.
External factory dependencies passed to the event are not the empty
factoryDeps array in the transaction. Offsets of the five dynamic
members are relative to the 19-word tuple after the outer offset.
Messaging.sol 87-114, Config.sol 35,121,132-146,180,277,294.
-/

structure GenesisArgs where
  deployer : Address
  fixedData : Buf
  additional : Buf

def dyn (xs : Buf) : Buf :=
  word xs.length ++ (xs ++ List.replicate ((32 - xs.length % 32) % 32) 0)

def genesisCall (g : GenesisArgs) : Buf :=
  let a := dyn g.fixedData
  method "genesisUpgrade(bool,uint256,address,bytes,bytes)" ++
    word 1 ++ word 5757 ++ word g.deployer.toNat ++ word 160 ++ word (160 + a.length) ++
    a ++ dyn g.additional

def upgradeData (g : GenesisArgs) : Buf :=
  method "upgrade(address,bytes)" ++ word 0x10001 ++ word 64 ++ dyn (genesisCall g)

def upgradeBytes (g : GenesisArgs) : Buf :=
  let data := dyn (upgradeData g)
  let y := 608 + data.length
  word 32 ++ body [126, 0x8007, 0x800f, 72000000, 800, 0, 0, 0, 33, 0, 0, 0, 0, 0] ++
    word 608 ++ word y ++ word (y + 32) ++ word (y + 64) ++ word (y + 96) ++
    data ++ body [0, 0, 0, 0]

def upgradeHash (g : GenesisArgs) : Hash := keccak (upgradeBytes g)

/-- TransactionValidator.sol 42-74,135-155,197-205. No Era overhead
on this branch. Fixed zero fields, from/to, empty arrays and nonce are
by construction. The bound is on tx.data, not the complete ABI. -/
def gasCheck (n : Nat) : Bool :=
  decide (72000000 / 800 ≤ 99000 ∧
    max (21000 + 40 * n) (351 * 800 + (2^35 + 99999999) / 100000000) ≤ 72000000)

theorem gas_iff (n : Nat) : gasCheck n = true ↔ n ≤ 1799475 := by
  have small : 351 * 800 + (2^35 + 99999999) / 100000000 ≤ (72000000 : Nat) := by decide
  have fit : 72000000 / 800 ≤ (99000 : Nat) := by decide
  rw [gasCheck, decide_eq_true_eq, Nat.max_le, and_iff_right fit, and_iff_left small]
  omega

def setDeadline (old : Scalar → Scalar) (v : Scalar) : Scalar → Scalar :=
  fun i => if i = v then BitVec.ofNat 256 (2^256 - 1) else old i

def activeAt (deadlines : Scalar → Scalar) (version now : Scalar) : Bool :=
  decide (now.toNat ≤ (deadlines version).toNat)

theorem active_initial (old : Scalar → Scalar) (v now : Scalar) :
    activeAt (setDeadline old v) v now = true := by
  have written : setDeadline old v v = BitVec.ofNat 256 (2^256 - 1) := by
    unfold setDeadline
    exact ite_eq_left rfl
  have top : (BitVec.ofNat 256 (2^256 - 1)).toNat = 2^256 - 1 := by decide
  rw [activeAt, written, top]
  apply decide_eq_true
  exact Nat.le_sub_one_of_lt now.isLt

/-! ## Direct initialization

Only the fresh proxy path. A missing or unsupported setup yields no
derived state. Failure here need not mean that an EVM call reverted.
DiamondInit.sol 47-62,80-122, ReentrancyGuard.sol 43-63. The timelock
is the *diamond* caller, while its own callers need per-chain roles.
RegisterZKChain.s.sol 207-229,411-489 and Admin.sol 372-401. The role
lookup includes the chain and operator. This particular route uses
the designated split operators, without implying that the contracts
reject every other grantee. DA manager permission, actual grants,
broadcast authority, pair provenance and role retention are external.
-/

inductive Role where
  | commit | prove | revertBatch
  deriving DecidableEq

structure Setup where
  inputs : InitReads
  args : GenesisArgs
  table : Scalar → Address
  deadlines : Scalar → Scalar
  chain : Scalar
  diamond : Address
  adapter : Address
  manager : Address
  admin : Address
  bridge : Address
  bridgeDiamond : Address
  configuredChain : Option Scalar
  baseToken : Address
  validium : Bool
  nominator : Scalar
  denominator : Scalar
  asset : Scalar
  timelock : Address
  permissionless : Address
  osImmutable : Bool
  daValidator : Address
  daCodeHash : Buf
  senderAdmin : Address
  pairAllowed : Bool
  permanent : Bool
  permanentAllowed : Bool
  commitOp : Address
  proveOp : Address
  executeOp : Address
  ethOp : Address
  roles : Address → Role → Address → Bool

def Setup.reg (z : Setup) : Registration := osRecord z.adapter z.inputs z.table

def setupOK (z : Setup) : Bool :=
  direct5757 z.adapter z.inputs z.table &&
  decide (z.chain = 5757 ∧ z.osImmutable = true ∧ z.inputs.root = releaseRoot ∧
    z.inputs.image = runtime key ∧ z.diamond ≠ 0 ∧ z.manager ≠ 0 ∧
    z.admin ≠ 0 ∧ z.bridge ≠ 0 ∧ z.asset ≠ 0 ∧ z.timelock ≠ 0 ∧
    z.daValidator ≠ 0 ∧ z.daCodeHash =
      word 0xd95fb52bfeda364dfea70b4671663629bdaa7bc8b1aedc965e3729ec8d0b9b85 ∧
    z.configuredChain.getD z.chain = z.chain ∧
    z.bridgeDiamond = z.diamond ∧ z.senderAdmin = z.admin ∧
    z.baseToken = 1 ∧ z.validium = false ∧ z.nominator = 1 ∧ z.denominator = 1 ∧
    z.pairAllowed = true ∧
    (z.permanent = true → z.permanentAllowed = true) ∧
    z.commitOp ≠ 0 ∧ z.proveOp ≠ 0 ∧ z.executeOp ≠ 0 ∧ z.ethOp ≠ 0 ∧
    z.commitOp ≠ z.proveOp ∧ z.commitOp ≠ z.executeOp ∧ z.proveOp ≠ z.executeOp) &&
  gasCheck (upgradeData z.args).length

theorem setup_fields {z : Setup} (ok : setupOK z = true) :
    registration z.adapter z.reg = true ∧ z.adapter ≠ 0 ∧ z.chain = 5757 ∧
    z.osImmutable = true ∧ z.inputs.settlement = 57 ∧
    z.reg.version = AdapterSource.packVersion 0 33 2 ∧
    (upgradeData z.args).length ≤ 1799475 := by
  unfold setupOK at ok
  obtain ⟨front, gas⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨branch, pins⟩ := Bool.and_eq_true_iff.mp front
  obtain ⟨chain, os, _⟩ := of_decide_eq_true pins
  obtain ⟨_, _, _, nz, _, _, _, settlement, _, _, _, version, _⟩ := direct_fields branch
  have valid := branch
  unfold direct5757 at valid
  have ver : z.reg.version = AdapterSource.packVersion 0 33 2 := by
    dsimp only [Setup.reg, osRecord]
    exact version
  exact ⟨(Bool.and_eq_true_iff.mp valid).2, nz, chain, os, settlement, ver,
    (gas_iff _).mp gas⟩

/-- Role subset read here, on the split-operator branch. ValidatorTimelock
161-182,221-228,249-263,303-330,333-348. The forwarded sender is the
timelock, never the operator. AccessControlEnumerablePerChainAddressUpgradeable
73-88,115-130,170-175. With the default role admins, grantRole checks
the chain admin after Bridgehub resolution. Its update is set insertion.
This projects the four completed broadcasts in RegisterZKChain 411-475.
Earlier grants on this or another diamond are retained. Partial broadcasts,
custom role admins or subsequent revocations require the actual role reads.
-/
def designated (z : Setup) : Role → Address
  | .commit => z.commitOp
  | .prove => z.proveOp
  | .revertBatch => z.ethOp

def addOperators (z : Setup) : Setup :=
  { z with roles := fun d role op =>
      if d = z.diamond ∧ op = designated z role then true else z.roles d role op }

theorem grant_at (z : Setup) (r : Role) :
    (addOperators z).roles z.diamond r (designated z r) = true := by
  change (if z.diamond = z.diamond ∧ designated z r = designated z r then true
    else z.roles z.diamond r (designated z r)) = true
  exact ite_eq_left ⟨rfl, rfl⟩

theorem grants_other (z : Setup) (d op : Address) (r : Role)
    (other : d ≠ z.diamond ∨ op ≠ designated z r) :
    (addOperators z).roles d r op = z.roles d r op := by
  change (if d = z.diamond ∧ op = designated z r then true else z.roles d r op) = _
  apply ite_eq_right
  intro both
  rcases other with bad | bad
  · exact bad both.1
  · exact bad both.2

theorem split_setup {z : Setup} (ok : setupOK z = true) :
    z.bridgeDiamond = z.diamond ∧ z.senderAdmin = z.admin ∧
    z.baseToken = 1 ∧ z.validium = false ∧ z.nominator = 1 ∧ z.denominator = 1 ∧
    setupOK (addOperators z) = true ∧
    (addOperators z).roles z.diamond .commit z.commitOp = true ∧
    (addOperators z).roles z.diamond .prove z.proveOp = true ∧
    (addOperators z).roles z.diamond .revertBatch z.ethOp = true := by
  have inputs := ok
  unfold setupOK at inputs
  have data := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inputs).1).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, bridge, sender,
    token, mode, num, den, _⟩ := of_decide_eq_true data
  exact ⟨bridge, sender, token, mode, num, den, ok,
    grant_at z .commit, grant_at z .prove, grant_at z .revertBatch⟩

/-- Relevant parts of ZKChainStorage, plus the CTM deadline mapping.
AdapterSource.State is the view at the forwarded call boundary, when
the lock is free. No aliases with the Sysgeth receipt index. -/
structure Store where
  view : AdapterSource.State
  executed : Scalar
  version : Scalar
  deadlines : Scalar → Scalar
  upgrade : Hash
  upgradeBatch : Scalar
  precommitment : Scalar
  da : Address
  scheme : Scalar

def initialView (z : Setup) : AdapterSource.State where
  lock := 1
  sender := z.timelock
  priority := false
  permissionless := z.permissionless
  validators := fun a => decide (a = z.timelock)
  settlement := 0
  verified := 0
  committed := 0
  cached := fun n => if n = 0 then z.reg.batchZero else word 0
  os := z.osImmutable
  chain := z.chain
  gas := 0
  logsOnly := false
  verifier := z.reg.verifierAtVersion z.reg.version

/-- BaseZkSyncUpgradeGenesis 25-81 permits the same version and sets
patchOnly=false. BaseZkSyncUpgrade 83-105,180-191,217-259 re-reads
the CTM verifier and writes the hash. The two lookups use the same
initialized table in this uninterrupted path. -/
def freshStore (z : Setup) : Store where
  view := initialView z
  executed := 0
  version := z.reg.version
  deadlines := setDeadline z.deadlines z.reg.version
  upgrade := upgradeHash z.args
  upgradeBatch := 0
  precommitment := 1
  da := z.daValidator
  scheme := 5

def initStore (z : Setup) : Option Store :=
  if setupOK z then some (freshStore z) else none

theorem unsupported {z : Setup} (bad : setupOK z = false) : initStore z = none := by
  rw [initStore, bad, ite_eq_right (by decide : ¬ false = true)]

theorem init_access (z : Setup) : access (initialView z) = none := by
  apply (access_iff _).mpr
  refine ⟨rfl, ?_, rfl⟩
  change decide (z.timelock = z.timelock) = true
  exact decide_eq_true rfl

theorem init_slot (z : Setup) : (initialView z).cached 0 = z.reg.batchZero := by
  change (if (0 : Scalar) = 0 then z.reg.batchZero else word 0) = _
  exact ite_eq_left rfl

theorem init_version {z : Setup} (ok : setupOK z = true) (now : Scalar) :
    (freshStore z).view.verifier = z.adapter ∧
    (freshStore z).version = AdapterSource.packVersion 0 33 2 ∧
    activeAt (freshStore z).deadlines (freshStore z).version now = true ∧
    (freshStore z).view.cached 0 = releaseZero := by
  obtain ⟨reg, _, _, _, _, ver, _⟩ := setup_fields ok
  obtain ⟨_, _, _, _, _, _, _, _, _, target, _, slot⟩ := registration_release reg
  exact ⟨target, ver, active_initial z.deadlines z.reg.version now, (init_slot z).trans slot⟩

/-! ## Independent commit bytes

The input is _commitData, after the external address and bounds
arguments. BatchDecoder.sol 29-31,62-85,144-173. Tag 4 is distinct
from proof tag 1. This reader recognizes the normal singleton layout
only. Unsupported offsets or additional array elements do not by
themselves certify a particular revert. An unsupported encoding tag
and empty input do revert on this branch. A tag-4 tail shorter than
its static 320-byte head cannot pass the ABI decoder.

ICommitter.sol 52-69. The nine previous words are followed by the
array offset 320, count 1, and element offset 32 relative to the
first offset word after the count. The dynamic bytes offset is 512
relative to the element. No upgrade digest is supplied by this ABI.
Keep both uint256 counts in full until the independent sender check.
-/

structure Entry where
  number : Scalar
  state : Scalar
  l1 : Scalar
  l2 : Scalar
  priority : Scalar
  deps : Scalar
  logs : Scalar
  scheme : Scalar
  da : Scalar
  firstTime : Scalar
  firstBlock : Scalar
  lastTime : Scalar
  lastBlock : Scalar
  chain : Scalar
  input : Buf
  settlement : Scalar
  deriving DecidableEq

structure Packet where
  last : Info
  next : Entry
  deriving DecidableEq

def narrow (x : Entry) : Bool :=
  decide (x.number.toNat < 2^64 ∧ x.firstTime.toNat < 2^64 ∧
    x.firstBlock.toNat < 2^64 ∧ x.lastTime.toNat < 2^64 ∧
    x.lastBlock.toNat < 2^64 ∧ x.scheme.toNat < 6)

def commitHead (x : Entry) : Scalars :=
  [320, 1, 32, x.number, x.state, x.l1, x.l2, x.priority, x.deps, x.logs,
   x.scheme, x.da, x.firstTime, x.firstBlock, x.lastTime, x.lastBlock,
   x.chain, 512, x.settlement]

def readHead (xs : Scalars) (input : Buf) : Option Entry :=
  match xs with
  | [a, count, elem, n, st, l1, l2, pr, dep, logs, scheme, da, ft, fb, lt, lb, chain, off, sl] =>
    if a = 320 ∧ count = 1 ∧ elem = 32 ∧ off = 512 then
      some ⟨n, st, l1, l2, pr, dep, logs, scheme, da, ft, fb, lt, lb, chain, input, sl⟩
    else none
  | _ => none

theorem read_head (x : Entry) : readHead (commitHead x) x.input = some x := by
  cases x
  unfold commitHead
  rewrite [readHead]
  exact ite_eq_left ⟨rfl, rfl, rfl, rfl⟩

def readEntry (raw : Buf) : Option Entry := do
  let h ← readMany 19 raw
  let bytes ← V33.NativeRoute.Finalized.pop h.2
  if bytes.1 ≤ bytes.2.length then
    let x ← readHead h.1 (bytes.2.take bytes.1)
    if narrow x then some x else none
  else none

def parseCommit : Buf → Option Packet
  | [] => none
  | tag :: raw =>
    if tag = 4 then do
      let old ← readInfo raw
      let x ← readEntry old.2
      some ⟨old.1, x⟩
    else none

def encodeCommit (old : Stored) (x : Entry) : Buf :=
  4 :: (body (fields old) ++ (body (commitHead x) ++ dyn x.input))

theorem read_entry (x : Entry) (widths : narrow x = true)
    (fits : x.input.length < 256^32) (pad : Buf) :
    readEntry (body (commitHead x) ++ (word x.input.length ++ (x.input ++ pad))) =
      some x := by
  let tail := x.input ++ pad
  have enough : x.input.length ≤ tail.length := by
    unfold tail
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have take : tail.take x.input.length = x.input := by unfold tail; rw [List.take_left]
  unfold readEntry
  refine Option.bind_eq_some_iff.mpr
    ⟨(commitHead x, word x.input.length ++ tail), many_iff.mpr ⟨rfl, rfl⟩, ?_⟩
  refine Option.bind_eq_some_iff.mpr
    ⟨(x.input.length, tail), V33.NativeRoute.Finalized.pop_iff.mpr ⟨fits, rfl⟩, ?_⟩
  change (if x.input.length ≤ tail.length then
    (readHead (commitHead x) (tail.take x.input.length)).bind
      (fun y => if narrow y then some y else none) else none) = some x
  rw [ite_eq_left enough, take, read_head, Option.bind_some, ite_eq_left widths]

theorem parse_encoded (old : Stored) (x : Entry) (widths : narrow x = true)
    (fits : x.input.length < 256^32) :
    parseCommit (encodeCommit old x) = some ⟨ofStored old, x⟩ := by
  rw [encodeCommit, parseCommit, ite_eq_left rfl]
  let tail := body (commitHead x) ++ dyn x.input
  have decoded : readEntry tail = some x :=
    read_entry x widths fits (List.replicate ((32 - x.input.length % 32) % 32) 0)
  refine Option.bind_eq_some_iff.mpr ⟨(ofStored old, tail), read_stored old tail, ?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨x, decoded, rfl⟩

theorem wrong_tag (tag : BitVec 8) (rest : Buf) (bad : tag ≠ 4) :
    parseCommit (tag :: rest) = none := by
  rw [parseCommit, ite_eq_right bad]

/-! ## Ordered Bitcoin DA calls

SyscoinL1DAValidatorZKsyncOS.sol 24-66, SyscoinDAUtils.sol 6-16.
The pinned validator returns two empty arrays, satisfying both blob
array checks of Committer.sol 441-464. These raw calls to 0x63 use
1400 gas. No type byte, no selector, no uniqueness or nonzero check.
Retain positional duplicates and stop at the first non-echo. Missing
or contradictory evidence does not supply a completed negative.
-/

structure Call63 where
  target : Address
  gas : Nat
  input : Buf
  reply : Reply
  deriving DecidableEq

def references (input : Buf) : List Buf :=
  (List.range (input.length / 32)).map fun i => (input.drop (32 * i)).take 32

def echoed (q : Buf) : Call63 := ⟨0x63, 1400, q, .returned q⟩

inductive DAResult where
  | ok | badLength | badOpening | reverted | wrongReply | unknown
  deriving DecidableEq

def walk : List Buf → List Call63 → DAResult
  | [], [] => .ok
  | [], _ :: _ => .unknown
  | _ :: _, [] => .unknown
  | q :: qs, c :: cs =>
    if c.target = 0x63 ∧ c.gas = 1400 ∧ c.input = q then
      match c.reply with
      | .unresolved => .unknown
      | .reverted _ => .reverted
      | .returned raw =>
        if raw.length = 32 ∧ raw = q then walk qs cs else .wrongReply
    else .unknown

theorem walk_exact {qs : List Buf} {cs : List Call63} (ok : walk qs cs = .ok) :
    cs = qs.map echoed ∧ ∀ q ∈ qs, q.length = 32 := by
  induction qs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨rfl, by simp⟩
    | cons c cs => rw [walk] at ok; contradiction
  | cons q qs ih =>
    cases cs with
    | nil => rw [walk] at ok; contradiction
    | cons c cs =>
      rcases c with ⟨a, g, input, reply⟩
      rw [walk] at ok
      split at ok
      · rename_i same
        obtain ⟨addr, gas, arg⟩ := same
        cases reply with
        | unresolved =>
          change DAResult.unknown = DAResult.ok at ok
          contradiction
        | reverted reason =>
          change DAResult.reverted = DAResult.ok at ok
          contradiction
        | returned raw =>
          change (if raw.length = 32 ∧ raw = q then walk qs cs else .wrongReply) = DAResult.ok at ok
          split at ok
          · rename_i correct
            obtain ⟨len, eq⟩ := correct
            obtain ⟨tail, sizes⟩ := ih ok
            change a = 0x63 at addr
            change g = 1400 at gas
            change input = q at arg
            subst a
            subst g
            subst input
            subst raw
            subst cs
            refine ⟨rfl, ?_⟩
            intro b mem
            rcases List.mem_cons.mp mem with rfl | h
            · exact len
            · exact sizes b h
          · contradiction
      · contradiction

def daCheck (x : Entry) (cs : List Call63) : DAResult :=
  if x.input.length = 0 ∨ x.input.length % 32 ≠ 0 ∨ 32 < x.input.length / 32 then
    .badLength
  else if uint (keccak x.input) ≠ x.da then .badOpening
  else walk (references x.input) cs

theorem da_exact {x : Entry} {cs : List Call63} (ok : daCheck x cs = .ok) :
    x.input.length = 32 * cs.length ∧ 1 ≤ cs.length ∧ cs.length ≤ 32 ∧
    uint (keccak x.input) = x.da ∧ cs = (references x.input).map echoed := by
  unfold daCheck at ok
  split at ok
  · contradiction
  · rename_i shape
    split at ok
    · contradiction
    · rename_i same
      have eq := (walk_exact ok).1
      have len : cs.length = x.input.length / 32 := by
        rw [eq, List.length_map, references, List.length_map, List.length_range]
      have nz : x.input.length ≠ 0 := fun h => shape (Or.inl h)
      have aligned : x.input.length % 32 = 0 :=
        Decidable.byContradiction (fun h => shape (Or.inr (Or.inl h)))
      have bound : ¬ 32 < x.input.length / 32 := fun h => shape (Or.inr (Or.inr h))
      exact ⟨by omega, by omega, by omega, Decidable.byContradiction same, eq⟩

/-! ## CommitterFacet storage transition

Committer.sol 153-174,218-241,283-329,418-550. The previous digest
on commit must be modern, unlike the previous digest on prove.
The temporary upgrade-number assignment is published only if the
transaction survives. No assumption that the upgrade digest is nonzero.
The untrusted range is emitted but excluded from the output hash.
-/

def applies (s : Store) : Bool :=
  decide (List.ofFn s.upgrade ≠ List.ofFn zero ∧ s.upgradeBatch = 0)

def usedUpgrade (s : Store) : Hash := if applies s then s.upgrade else zero

theorem first_upgrade (z : Setup) : usedUpgrade (freshStore z) = upgradeHash z.args := by
  unfold usedUpgrade
  split
  · rfl
  · rename_i skip
    have eq : List.ofFn (upgradeHash z.args) = List.ofFn zero := by
      apply Decidable.byContradiction
      intro ne
      apply skip
      unfold applies
      exact decide_eq_true ⟨ne, rfl⟩
    exact (NativeChain.Boundary.ofFn_eq eq).symm

def output (x : Entry) (u : Hash) : Buf :=
  be 8 x.firstTime.toNat ++ be 8 x.lastTime.toNat ++ scalar x.scheme ++
  scalar x.da ++ scalar x.l1 ++ scalar x.l2 ++ scalar x.priority ++
  scalar x.logs ++ List.ofFn u ++ scalar x.deps ++ scalar x.settlement

def record (x : Entry) (u : Hash) : Info :=
  ⟨x.number, x.state, 0, x.l1, x.priority, x.deps, x.logs, 0, uint (keccak (output x u))⟩

structure Events where
  range : Scalar × Scalar × Scalar
  blockCommit : Scalar × Scalar × Scalar
  version : Scalar × Scalar × Hash

def events (s : Store) (x : Entry) : Events :=
  let b := record x (usedUpgrade s)
  ⟨(x.number, x.firstBlock, x.lastBlock), (b.number, b.state, b.commitment),
    (b.number, s.version, usedUpgrade s)⟩

def put (cache : Scalar → Buf) (b : Info) (i : Scalar) : Buf :=
  if i = b.number then b.digest else cache i

theorem put_at (cache : Scalar → Buf) (b : Info) :
    put cache b b.number = b.digest := by
  rw [put, ite_eq_left (Eq.refl b.number)]

theorem put_other (cache : Scalar → Buf) (b : Info) (i : Scalar) (ne : i ≠ b.number) :
    put cache b i = cache i := by
  rw [put, ite_eq_right ne]

def publish (s : Store) (x : Entry) : Store :=
  let b := record x (usedUpgrade s)
  { s with
    view := { s.view with cached := put s.view.cached b, committed := s.view.committed + 1 }
    upgradeBatch := if applies s then x.number else s.upgradeBatch }

theorem publish_effect (s : Store) (x : Entry) :
    let b := record x (usedUpgrade s)
    let t := publish s x
    t.view.committed = s.view.committed + 1 ∧ t.view.verified = s.view.verified ∧
    t.view.cached x.number = b.digest ∧
    (∀ i, i ≠ x.number → t.view.cached i = s.view.cached i) ∧
    t.upgrade = s.upgrade ∧ t.upgradeBatch = (if applies s then x.number else s.upgradeBatch) ∧
    (events s x).version = (x.number, s.version, usedUpgrade s) := by
  intro b t
  exact ⟨rfl, rfl, put_at s.view.cached b,
    fun i ne => put_other s.view.cached b i ne, rfl, rfl, rfl⟩

theorem access_publish (s : Store) (x : Entry) :
    access (publish s x).view = access s.view := rfl

structure Submission where
  diamond : Address
  operator : Address
  lo : Scalar
  hi : Scalar
  payload : Buf
  now : Scalar
  calls : List Call63

inductive Cause where
  | role | diamondGate (why : AdapterSource.Stop) | expired
  | empty | wrongEncoding | shortHead | bounds | previous | nextNumber
  | daLength | daCommitment | daRevert | daResponse
  | priorityCount | arithmetic | tooOld | tooNew | orderTime
  | chain | scheme | settlement | blockRange | outerRevert
  deriving DecidableEq

inductive Outcome where
  | failed (why : Cause)
  | unknown
  | applied (packet : Packet)
  deriving DecidableEq

/-- The supported path has settlement and immutable L1 ID both 57.
There is no relay call. The block range is tested after DA and time.
The independent values lo and hi are decoded external arguments. -/
def finishCommit (s : Store) (req : Submission) (p : Packet) : Outcome :=
  if s.view.priority = true ∧ (p.next.l2 ≠ 0 ∨ p.next.l1 = 0) then .failed .priorityCount
  else if req.now.toNat < 259200 then .failed .arithmetic
  else if p.next.firstTime.toNat < req.now.toNat - 259200 then .failed .tooOld
  else if 2^256 ≤ req.now.toNat + 3600 then .failed .arithmetic
  else if req.now.toNat + 3600 < p.next.lastTime.toNat then .failed .tooNew
  else if p.next.lastTime < p.next.firstTime then .failed .orderTime
  else if p.next.chain ≠ s.view.chain then .failed .chain
  else if p.next.scheme ≠ s.scheme then .failed .scheme
  else if p.next.settlement ≠ 57 then .failed .settlement
  else if p.next.lastBlock < p.next.firstBlock then .failed .blockRange
  else if s.view.committed.toNat + 1 ≥ 2^256 then .failed .arithmetic
  else .applied p

def afterDA (s : Store) (req : Submission) (p : Packet) : DAResult → Outcome
  | .badLength => .failed .daLength
  | .badOpening => .failed .daCommitment
  | .reverted => .failed .daRevert
  | .wrongReply => .failed .daResponse
  | .unknown => .unknown
  | .ok => finishCommit s req p

def admitPacket (s : Store) (req : Submission) (p : Packet) : Outcome :=
  if p.next.number ≠ req.lo ∨ p.next.number ≠ req.hi then .failed .bounds
  else if s.view.cached s.view.committed ≠ p.last.digest then .failed .previous
  else if 2^64 ≤ p.last.number.toNat + 1 then .failed .arithmetic
  else if p.next.number.toNat ≠ p.last.number.toNat + 1 then .failed .nextNumber
  else afterDA s req p (daCheck p.next req.calls)

/-- Caller scope is the direct timelock, not an arbitrary alternative
resolver. A different target or unsupported frame has unknown semantics
here. Role denial at the correct timelock is an actual failure. -/
def decodeAttempt (s : Store) (req : Submission) : Outcome :=
  match parseCommit req.payload with
  | none =>
    match req.payload with
    | [] => .failed .empty
    | tag :: raw =>
      if tag ≠ 4 then .failed .wrongEncoding
      else if raw.length < 320 then .failed .shortHead else .unknown
  | some p => admitPacket s req p

def commit (z : Setup) (s : Store) (req : Submission) : Outcome :=
  if req.diamond ≠ z.diamond ∨ req.operator ≠ z.commitOp then .unknown
  else if z.roles req.diamond .commit req.operator = false then .failed .role
  else match access s.view with
    | some why => .failed (.diamondGate why)
    | none =>
      if activeAt s.deadlines s.version req.now = false then .failed .expired
      else if s.view.os = false ∨ s.da ≠ z.daValidator ∨ s.scheme ≠ 5 then .unknown
      else decodeAttempt s req

/-- Transaction survival is separate from inner function return. -/
def finalize (survives : Bool) : Outcome → Outcome
  | .applied p => if survives then .applied p else .failed .outerRevert
  | .failed why => .failed why
  | .unknown => if survives then .unknown else .failed .outerRevert

def retain (s : Store) : Outcome → Option Store
  | .failed _ => some s
  | .unknown => none
  | .applied p => some (publish s p.next)

def emitted (s : Store) : Outcome → Option (List Events)
  | .failed _ => some []
  | .unknown => none
  | .applied p => some [events s p.next]

theorem failed_commit (s : Store) (why : Cause) :
    retain s (.failed why) = some s ∧ emitted s (.failed why) = some [] := ⟨rfl, rfl⟩

theorem outer_rollback (s : Store) (o : Outcome) :
    retain s (finalize false o) = some s ∧ emitted s (finalize false o) = some [] := by
  cases o <;> exact ⟨rfl, rfl⟩

theorem no_setup_state {z : Setup} (bad : setupOK z = false) (req : Submission)
    (survives : Bool) :
    (initStore z).bind (fun s => retain s (finalize survives (commit z s req))) = none := by
  rw [unsupported bad, Option.bind_none]

/-- Decompose success through small, stage-local inversions. No post-state
or digest equation is an input to the raw submission check. -/
theorem finish_only {s : Store} {req : Submission} {p q : Packet}
    (ok : finishCommit s req p = .applied q) : p = q := by
  unfold finishCommit at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  exact Outcome.applied.inj ok

theorem after_da_only {s : Store} {req : Submission} {p q : Packet} {d : DAResult}
    (ok : afterDA s req p d = .applied q) : d = .ok ∧ p = q := by
  cases d with
  | ok => exact ⟨rfl, finish_only ok⟩
  | badLength | badOpening | reverted | wrongReply | unknown =>
    rw [afterDA] at ok
    contradiction

theorem admit_only {s : Store} {req : Submission} {p q : Packet}
    (ok : admitPacket s req p = .applied q) :
    p = q ∧ p.next.number = req.lo ∧ p.next.number = req.hi ∧
    s.view.cached s.view.committed = p.last.digest ∧
    p.next.number.toNat = p.last.number.toNat + 1 ∧ daCheck p.next req.calls = .ok := by
  unfold admitPacket at ok
  split at ok
  · contradiction
  · rename_i bounds
    split at ok
    · contradiction
    · rename_i old
      split at ok
      · contradiction
      · split at ok
        · contradiction
        · rename_i adj
          obtain ⟨da, same⟩ := after_da_only ok
          exact ⟨same, Decidable.byContradiction (fun h => bounds (Or.inl h)),
            Decidable.byContradiction (fun h => bounds (Or.inr h)),
            Decidable.byContradiction old, Decidable.byContradiction adj, da⟩

theorem decoded_only {s : Store} {req : Submission} {p : Packet}
    (ok : decodeAttempt s req = .applied p) :
    parseCommit req.payload = some p ∧ admitPacket s req p = .applied p := by
  cases parsed : parseCommit req.payload with
  | none =>
    rw [decodeAttempt, parsed] at ok
    change (match req.payload with
      | [] => Outcome.failed .empty
      | tag :: raw =>
        if tag ≠ 4 then .failed .wrongEncoding
        else if raw.length < 320 then .failed .shortHead else .unknown) = .applied p at ok
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · split at ok <;> contradiction
  | some q =>
    rw [decodeAttempt, parsed] at ok
    change admitPacket s req q = .applied p at ok
    have eq := (admit_only ok).1
    subst q
    exact ⟨rfl, ok⟩

theorem commit_only {z : Setup} {s : Store} {req : Submission} {p : Packet}
    (ok : commit z s req = .applied p) :
    req.diamond = z.diamond ∧ req.operator = z.commitOp ∧
    z.roles req.diamond .commit req.operator = true ∧
    parseCommit req.payload = some p ∧ admitPacket s req p = .applied p := by
  unfold commit at ok
  split at ok
  · contradiction
  · rename_i scope
    split at ok
    · contradiction
    · rename_i role
      have grant : z.roles req.diamond .commit req.operator = true := by
        cases h : z.roles req.diamond .commit req.operator with
        | false => exact (role h).elim
        | true => rfl
      cases gate : access s.view with
      | some why => rw [gate] at ok; contradiction
      | none =>
        rw [gate] at ok
        change (if activeAt s.deadlines s.version req.now = false then Outcome.failed .expired
          else if s.view.os = false ∨ s.da ≠ z.daValidator ∨ s.scheme ≠ 5 then .unknown
          else decodeAttempt s req) = .applied p at ok
        split at ok
        · contradiction
        · split at ok
          · contradiction
          · exact ⟨Decidable.byContradiction (fun h => scope (Or.inl h)),
              Decidable.byContradiction (fun h => scope (Or.inr h)), grant, decoded_only ok⟩

theorem finalized_only {o : Outcome} {p : Packet} {survives : Bool}
    (ok : finalize survives o = .applied p) : survives = true ∧ o = .applied p := by
  cases o with
  | failed why => rw [finalize] at ok; contradiction
  | applied q =>
    rw [finalize] at ok
    split at ok
    · rename_i keep
      exact ⟨keep, ok⟩
    · contradiction
  | unknown =>
    rw [finalize] at ok
    split at ok <;> contradiction

/-! ## Independent sender and storage reads

Only the fields actually present in Pending are compared. firstBlock,
lastBlock and the DA bytes stay on the commit side. The upgrade word
comes from genesis, not a submitted field of CommitBatchInfoZKsyncOS.
The extra old-record comparison is a correspondence check, not another
on-chain guard. Two distinct inputs to a digest need not be equal.
-/

def projectEntry (p : Pending) (fb lb : Scalar) (input : Buf) : Entry :=
  ⟨wide p.number, uint p.state, wide p.l1, wide p.l2, uint p.priority,
   uint p.dependencies, uint p.logs, 5, uint p.da, wide p.firstTime, fb,
   wide p.lastTime, lb, 5757, input, 57⟩

theorem output_bytes (p : Pending) (fb lb : Scalar) (input : Buf) :
    output (projectEntry p fb lb input) (p.upgrade.getD zero) = packedOutput p := by
  have small : (5 : Scalar).toNat = 5 := by decide
  have sl : (57 : Scalar).toNat = 57 := by decide
  simp only [output, projectEntry, packedOutput, scalar, word, widen, uint_bytes, small, sl]

theorem record_eq (p : Pending) (fb lb : Scalar) (input : Buf) :
    record (projectEntry p fb lb input) (p.upgrade.getD zero) = ofStored (intoStored p) := by
  rewrite [record, output_bytes]
  rfl

theorem old_bytes (old : Stored) (last : Info)
    (same : body (fields old) = body last.words) : ofStored old = last := by
  have left : readMany 9 (body (fields old)) = some (fields old, []) :=
    many_iff.mpr ⟨rfl, (List.append_nil _).symm⟩
  have right : readMany 9 (body last.words) = some (last.words, []) :=
    many_iff.mpr ⟨rfl, (List.append_nil _).symm⟩
  rw [same] at left
  have eq : (ofStored old).words = last.words :=
    (AdapterSource.stored_encodings old).1.trans (Prod.mk.inj (Option.some.inj (left.symm.trans right))).1
  let rebuild : Scalars → Info := fun xs =>
    match xs with
    | [n, st, i, l, pr, d, logs, tm, c] => ⟨n, st, i, l, pr, d, logs, tm, c⟩
    | _ => last
  exact congrArg rebuild eq

def agree (z : Setup) (t : HistoryRead.Runtime) (p : Packet) : Bool :=
  decide (t.addresses.diamond = z.diamond ∧ t.addresses.adapter = z.adapter ∧
    p.last = genesisInfo releaseRoot ∧ body (fields t.old) = body p.last.words ∧
    p.next = projectEntry t.pending p.next.firstBlock p.next.lastBlock p.next.input ∧
    List.ofFn (upgradeHash z.args) = List.ofFn (t.pending.upgrade.getD zero))

theorem agree_parts {z : Setup} {t : HistoryRead.Runtime} {p : Packet}
    (ok : agree z t p = true) :
    t.addresses.diamond = z.diamond ∧ t.addresses.adapter = z.adapter ∧
    p.last.number = 0 ∧ ofStored t.old = genesisInfo releaseRoot ∧
    output p.next (usedUpgrade (freshStore z)) = packedOutput t.pending ∧
    record p.next (usedUpgrade (freshStore z)) = ofStored (intoStored t.pending) := by
  unfold agree at ok
  obtain ⟨diamond, target, gen, same, entry, upgrade⟩ := of_decide_eq_true ok
  have u := (first_upgrade z).trans (NativeChain.Boundary.ofFn_eq upgrade)
  refine ⟨diamond, target, congrArg Info.number gen, (old_bytes t.old p.last same).trans gen,
    ?_, ?_⟩
  · rw [u, entry, output_bytes]
  · rw [u, entry, record_eq]

/-- Each stage is independently evaluated. Failure to link a successful
commit never changes its persisted state. In particular a later role
denial cannot erase the commit. -/
structure Attempt where
  setup : Setup
  sub : Submission
  survives : Bool
  prover : Address

def outcomeOf (a : Attempt) : Outcome :=
  finalize a.survives (commit a.setup (freshStore a.setup) a.sub)

def commitState (a : Attempt) : Option Store :=
  (initStore a.setup).bind (fun s => retain s (outcomeOf a))

def proverOK (a : Attempt) : Bool :=
  decide (a.prover = a.setup.proveOp) && a.setup.roles a.setup.diamond .prove a.prover

def linked (a : Attempt) (t : HistoryRead.Runtime) : Option Packet :=
  if setupOK a.setup then
    match outcomeOf a with
    | .applied p => if proverOK a && agree a.setup t p then some p else none
    | _ => none
  else none

theorem linked_iff {a : Attempt} {t : HistoryRead.Runtime} {p : Packet} :
    linked a t = some p ↔ setupOK a.setup = true ∧ outcomeOf a = .applied p ∧
      proverOK a = true ∧ agree a.setup t p = true := by
  constructor
  · intro h
    unfold linked at h
    split at h
    · rename_i init
      cases seen : outcomeOf a with
      | applied q =>
        rw [seen] at h
        change (if proverOK a && agree a.setup t q then some q else none) = some p at h
        split at h
        · rename_i pass
          have eq := Option.some.inj h
          subst q
          exact ⟨init, rfl, Bool.and_eq_true_iff.mp pass⟩
        · cases h
      | failed why => rw [seen] at h; cases h
      | unknown => rw [seen] at h; cases h
    · cases h
  · rintro ⟨init, seen, allowed, matched⟩
    have both := Bool.and_eq_true_iff.mpr ⟨allowed, matched⟩
    rw [linked, ite_eq_left init, seen]
    change (if proverOK a && agree a.setup t p then some p else none) = some p
    exact ite_eq_left both

def committed (z : Setup) (p : Packet) := publish (freshStore z) p.next

theorem state_written {a : Attempt} {p : Packet} (init : setupOK a.setup = true)
    (seen : outcomeOf a = .applied p) :
    commitState a = some (committed a.setup p) := by
  rewrite [commitState, initStore, ite_eq_left init, Option.bind_some, seen]
  rfl

theorem state_retained {a : Attempt} {why : Cause} (init : setupOK a.setup = true)
    (seen : outcomeOf a = .failed why) :
    commitState a = some (freshStore a.setup) ∧ (freshStore a.setup).view.committed = 0 ∧
    (freshStore a.setup).view.verified = 0 ∧ (freshStore a.setup).upgradeBatch = 0 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  rewrite [commitState, initStore, ite_eq_left init, Option.bind_some, seen]
  rfl

theorem role_denied {a : Attempt} {p : Packet} (init : setupOK a.setup = true)
    (seen : outcomeOf a = .applied p) (denied : proverOK a = false)
    (t : HistoryRead.Runtime) :
    commitState a = some (committed a.setup p) ∧ linked a t = none := by
  refine ⟨state_written init seen, ?_⟩
  rw [linked, ite_eq_left init, seen]
  change (if proverOK a && agree a.setup t p then some p else none) = none
  rewrite [denied]
  rfl

theorem linked_source {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    (ok : linked a t = some p) :
    a.survives = true ∧ a.sub.operator = a.setup.commitOp ∧
    a.setup.roles a.sub.diamond .commit a.sub.operator = true ∧
    a.prover = a.setup.proveOp ∧ a.setup.roles a.setup.diamond .prove a.prover = true ∧
    parseCommit a.sub.payload = some p ∧ a.sub.lo = 1 ∧ a.sub.hi = 1 ∧
    p.next.number = 1 ∧ daCheck p.next a.sub.calls = .ok := by
  obtain ⟨_, seen, allow, both⟩ := linked_iff.mp ok
  unfold outcomeOf at seen
  obtain ⟨kept, called⟩ := finalized_only seen
  obtain ⟨_, who, role, decoded, admitted⟩ := commit_only called
  obtain ⟨_, lo, hi, _, adjacent, da⟩ := admit_only admitted
  have prev := (agree_parts both).2.2.1
  rw [prev] at adjacent
  have n : p.next.number = 1 := by
    apply BitVec.toNat_inj.mp
    exact adjacent
  unfold proverOK at allow
  obtain ⟨sender, auth⟩ := Bool.and_eq_true_iff.mp allow
  exact ⟨kept, who, role, of_decide_eq_true sender, auth, decoded,
    lo.symm.trans n, hi.symm.trans n, n, da⟩

/-! ## Forward direction

Factor the success proof through the byte reader, the DA loop and
the timestamp tests. In particular the commit-time previous hash,
the active version and the counter arithmetic come from initialization.
No premise describes the return of commit, finalize or linked.
-/

private theorem excludes_ne {α : Type} {x y : α} (h : x = y) : ¬ (x ≠ y) :=
  fun ne => ne h

theorem walk_echo (qs : List Buf) (sizes : ∀ q ∈ qs, q.length = 32) :
    walk qs (qs.map echoed) = .ok := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have sent : (echoed q).target = 0x63 ∧ (echoed q).gas = 1400 ∧
        (echoed q).input = q := ⟨rfl, rfl, rfl⟩
    have pass : q.length = 32 ∧ q = q := ⟨sizes q List.mem_cons_self, rfl⟩
    change walk (q :: qs) (echoed q :: qs.map echoed) = .ok
    rw [walk, ite_eq_left sent]
    change (if q.length = 32 ∧ q = q then walk qs (qs.map echoed)
      else DAResult.wrongReply) = .ok
    rw [ite_eq_left pass]
    exact ih (fun b h => sizes b (List.mem_cons.mpr (Or.inr h)))

theorem da_from_bytes {x : Entry} {cs : List Call63}
    (nonempty : x.input.length ≠ 0) (aligned : x.input.length % 32 = 0)
    (cap : x.input.length / 32 ≤ 32) (opening : uint (keccak x.input) = x.da)
    (calls : cs = (references x.input).map echoed) : daCheck x cs = .ok := by
  have shape : ¬ (x.input.length = 0 ∨ x.input.length % 32 ≠ 0 ∨
      32 < x.input.length / 32) := by
    rintro (empty | bad | large)
    · exact nonempty empty
    · exact bad aligned
    · exact Nat.not_lt_of_ge cap large
  rw [daCheck, ite_eq_right shape, ite_eq_right (excludes_ne opening), calls]
  apply walk_echo
  intro q h
  unfold references at h
  obtain ⟨i, idx, rfl⟩ := List.mem_map.mp h
  have before := List.mem_range.mp idx
  rw [List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

theorem finish_normal {s : Store} {req : Submission} {p : Packet}
    (normal : s.view.priority = false) (start : s.view.committed = 0)
    (floor : 259200 ≤ req.now.toNat)
    (age : req.now.toNat - 259200 ≤ p.next.firstTime.toNat)
    (room : req.now.toNat + 3600 < 2^256)
    (future : p.next.lastTime.toNat ≤ req.now.toNat + 3600)
    (times : ¬ p.next.lastTime < p.next.firstTime)
    (chain : p.next.chain = s.view.chain) (scheme : p.next.scheme = s.scheme)
    (settlement : p.next.settlement = 57) (blocks : ¬ p.next.lastBlock < p.next.firstBlock) :
    finishCommit s req p = .applied p := by
  have quiet : ¬ (s.view.priority = true ∧ (p.next.l2 ≠ 0 ∨ p.next.l1 = 0)) :=
    fun h => Bool.false_ne_true (normal.symm.trans h.1)
  have inc : ¬ s.view.committed.toNat + 1 ≥ 2^256 := by rw [start]; decide
  unfold finishCommit
  rw [ite_eq_right quiet, ite_eq_right (Nat.not_lt_of_ge floor),
    ite_eq_right (Nat.not_lt_of_ge age), ite_eq_right (Nat.not_le_of_lt room),
    ite_eq_right (Nat.not_lt_of_ge future), ite_eq_right times,
    ite_eq_right (excludes_ne chain), ite_eq_right (excludes_ne scheme),
    ite_eq_right (excludes_ne settlement), ite_eq_right blocks, ite_eq_right inc]

theorem commit_first {z : Setup} {req : Submission} {p : Packet}
    (init : setupOK z = true)
    (target : req.diamond = z.diamond) (sender : req.operator = z.commitOp)
    (granted : z.roles req.diamond .commit req.operator = true)
    (parsed : parseCommit req.payload = some p)
    (lo : req.lo = 1) (hi : req.hi = 1)
    (old : p.last = genesisInfo releaseRoot) (one : p.next.number = 1)
    (da : daCheck p.next req.calls = .ok)
    (finish : finishCommit (freshStore z) req p = .applied p) :
    commit z (freshStore z) req = .applied p := by
  let s := freshStore z
  obtain ⟨_, _, active, slot⟩ := init_version init req.now
  have cached : s.view.cached s.view.committed = p.last.digest :=
    slot.trans (genesis_digest.symm.trans (congrArg Info.digest old.symm))
  have n : p.last.number = 0 := congrArg Info.number old
  have safe : ¬ 2^64 ≤ p.last.number.toNat + 1 := by rw [n]; decide
  have adjacent : p.next.number.toNat = p.last.number.toNat + 1 := by
    rewrite [one, n]
    rfl
  have bounds : ¬ (p.next.number ≠ req.lo ∨ p.next.number ≠ req.hi) := by
    rintro (left | right)
    · exact left (one.trans lo.symm)
    · exact right (one.trans hi.symm)
  have accepted : admitPacket s req p = .applied p := by
    rewrite [admitPacket, ite_eq_right bounds, ite_eq_right (excludes_ne cached),
      ite_eq_right safe, ite_eq_right (excludes_ne adjacent), da]
    exact finish
  have resolved : decodeAttempt s req = .applied p := by
    rewrite [decodeAttempt, parsed]
    exact accepted
  have scope : ¬ (req.diamond ≠ z.diamond ∨ req.operator ≠ z.commitOp) := by
    rintro (addr | op)
    · exact addr target
    · exact op sender
  have role : ¬ z.roles req.diamond .commit req.operator = false :=
    fun h => Bool.false_ne_true (h.symm.trans granted)
  have gate : access s.view = none := init_access z
  have valid : ¬ activeAt s.deadlines s.version req.now = false :=
    fun h => Bool.false_ne_true (h.symm.trans active)
  have os : s.view.os = true := (setup_fields init).2.2.2.1
  have branch : ¬ (s.view.os = false ∨ s.da ≠ z.daValidator ∨ s.scheme ≠ 5) := by
    rintro (mode | addr | alg)
    · exact Bool.false_ne_true (mode.symm.trans os)
    · exact addr rfl
    · exact alg rfl
  change commit z s req = _
  rw [commit, ite_eq_right scope, ite_eq_right role, gate]
  change (if activeAt s.deadlines s.version req.now = false then Outcome.failed .expired
    else if s.view.os = false ∨ s.da ≠ z.daValidator ∨ s.scheme ≠ 5 then .unknown
    else decodeAttempt s req) = _
  rewrite [ite_eq_right valid, ite_eq_right branch]
  exact resolved

/-- Raw submission, independent sender and external observations suffice.
For an ordinary encoder parse_encoded discharges parsed. The two
transaction outcomes are kept separate, so survives concerns commit
only. In particular no successful receipt is required here. -/
theorem link_from_fields {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    (init : setupOK a.setup = true)
    (target : a.sub.diamond = a.setup.diamond) (sender : a.sub.operator = a.setup.commitOp)
    (granted : a.setup.roles a.sub.diamond .commit a.sub.operator = true)
    (operator : a.prover = a.setup.proveOp)
    (proveRole : a.setup.roles a.setup.diamond .prove a.prover = true)
    (parsed : parseCommit a.sub.payload = some p) (aligned : agree a.setup t p = true)
    (lo : a.sub.lo = 1) (hi : a.sub.hi = 1) (number : wide t.pending.number = 1)
    (nonempty : p.next.input.length ≠ 0) (multiple : p.next.input.length % 32 = 0)
    (cap : p.next.input.length / 32 ≤ 32) (opening : uint (keccak p.next.input) = p.next.da)
    (calls : a.sub.calls = (references p.next.input).map echoed)
    (floor : 259200 ≤ a.sub.now.toNat)
    (age : a.sub.now.toNat - 259200 ≤ p.next.firstTime.toNat)
    (room : a.sub.now.toNat + 3600 < 2^256)
    (future : p.next.lastTime.toNat ≤ a.sub.now.toNat + 3600)
    (times : ¬ p.next.lastTime < p.next.firstTime)
    (blocks : ¬ p.next.lastBlock < p.next.firstBlock) (kept : a.survives = true) :
    linked a t = some p := by
  have fieldsOK := aligned
  unfold agree at fieldsOK
  obtain ⟨_, _, gen, _, entry, _⟩ := of_decide_eq_true fieldsOK
  have n : p.next.number = 1 := (congrArg Entry.number entry).trans number
  have id : (freshStore a.setup).view.chain = 5757 := (setup_fields init).2.2.1
  have chain : p.next.chain = (freshStore a.setup).view.chain :=
    (congrArg Entry.chain entry).trans id.symm
  have finish : finishCommit (freshStore a.setup) a.sub p = .applied p :=
    finish_normal (s := freshStore a.setup) (req := a.sub) (p := p)
      rfl rfl floor age room future times chain
      (congrArg Entry.scheme entry) (congrArg Entry.settlement entry) blocks
  have da : daCheck p.next a.sub.calls = .ok :=
    da_from_bytes (x := p.next) nonempty multiple cap opening calls
  have accepted := commit_first init target sender granted parsed lo hi gen n da finish
  refine linked_iff.mpr ⟨init, ?_, ?_, aligned⟩
  · rewrite [outcomeOf, accepted, kept]
    rfl
  · unfold proverOK
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true operator, proveRole⟩

/-! ## Read back both slots, independently of a receipt answer -/

theorem committed_zero (z : Setup) (p : Packet) (one : p.next.number = 1) :
    (committed z p).view.cached 0 = z.reg.batchZero := by
  let b := record p.next (usedUpgrade (freshStore z))
  have ne : (0 : Scalar) ≠ b.number := by
    change (0 : Scalar) ≠ p.next.number
    rw [one]
    decide
  exact (put_other (initialView z).cached b 0 ne).trans (init_slot z)

theorem committed_access (z : Setup) (p : Packet) :
    access (committed z p).view = none :=
  (access_publish (freshStore z) p.next).trans (init_access z)

theorem linked_writes {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    (ok : linked a t = some p) :
    let s := committed a.setup p
    commitState a = some s ∧ s.view.committed = 1 ∧ s.view.verified = 0 ∧ s.executed = 0 ∧
    s.view.cached 0 = a.setup.reg.batchZero ∧
    s.view.cached 1 = (ofStored (intoStored t.pending)).digest ∧
    s.upgradeBatch = (if List.ofFn (upgradeHash a.setup.args) = List.ofFn zero then 0 else 1) ∧
    (events (freshStore a.setup) p.next).version =
      (1, AdapterSource.packVersion 0 33 2, upgradeHash a.setup.args) := by
  intro s
  obtain ⟨init, seen, _, same⟩ := linked_iff.mp ok
  obtain ⟨_, _, _, _, _, _, _, _, one, _⟩ := linked_source ok
  have matchRecord := (agree_parts same).2.2.2.2.2
  have ver := (init_version init a.sub.now).2.1
  obtain ⟨_, _, hit, _, _, flag, report⟩ := publish_effect (freshStore a.setup) p.next
  rw [one, matchRecord] at hit
  rw [one, ver, first_upgrade] at report
  refine ⟨state_written init seen, rfl, rfl, rfl, committed_zero a.setup p one, hit, ?_, report⟩
  rw [one] at flag
  refine flag.trans ?_
  by_cases eq : List.ofFn (upgradeHash a.setup.args) = List.ofFn zero
  · have no : applies (freshStore a.setup) = false := by
      unfold applies
      apply decide_eq_false
      exact fun h => h.1 eq
    rewrite [ite_eq_right (show ¬ applies (freshStore a.setup) = true from
      fun h => Bool.false_ne_true (no.symm.trans h)), ite_eq_left eq]
    rfl
  · have yes : applies (freshStore a.setup) = true := by
      unfold applies
      exact decide_eq_true ⟨eq, rfl⟩
    rw [ite_eq_left yes, ite_eq_right eq]

theorem linked_reads {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    (ok : linked a t = some p) :
    let s := (committed a.setup p).view
    registration t.addresses.adapter a.setup.reg = true ∧ firstReads s t a.setup.reg = true ∧
    access s = none ∧ s.cached 1 = (ofStored (intoStored t.pending)).digest ∧
    (1 : Scalar) ≤ s.committed := by
  intro s
  obtain ⟨init, _, _, aligned⟩ := linked_iff.mp ok
  obtain ⟨reg, nz, chain, os, _⟩ := setup_fields init
  obtain ⟨_, target, _, priorEq, _⟩ := agree_parts aligned
  obtain ⟨_, count, before, _, origin, actual, _⟩ := linked_writes ok
  have chosen : s.verifier = a.setup.adapter := (init_version init a.sub.now).1
  have r : registration t.addresses.adapter a.setup.reg = true := by rw [target]; exact reg
  have limit : (1 : Scalar) ≤ s.committed :=
    (congrArg (fun n : Scalar => (1 : Scalar) ≤ n) count).mpr (by decide)
  refine ⟨r, ?_, committed_access a.setup p, actual, limit⟩
  unfold firstReads
  exact decide_eq_true ⟨os, chain, Or.inl rfl, rfl, fun e => nz (chosen.symm.trans e),
    rfl, before, origin, priorEq⟩

theorem linked_ready {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    (ok : linked a t = some p) : ready (committed a.setup p).view t = true := by
  obtain ⟨reg, reads, gate, slot, bound⟩ := linked_reads ok
  exact (first_ready_iff (t := t) reg reads).mpr ⟨gate, slot, bound⟩

/-! ## Executor proof write and rollback

Executor.sol 203-267. The update affects the verified counter only.
An unresolved callback gives no known state. A completed false,
subcall revert or later transaction revert preserves the pre-proof
state. Core's verification and omission branches are separate from
this storage projection. No sidecar is inferred from commitment.
-/

def setVerified (s : Store) (n : Scalar) : Store :=
  { s with view := { s.view with verified := n } }

def proofState (s : Store) (result : AdapterSource.Result) : Option Store :=
  (after s.view.verified result).map (setVerified s)

theorem retain_proof (s : Store) (n : Scalar) (target : Address) (msg reason : Buf) :
    proofState s (.called target n msg (.returned (boolWord false))) = some s ∧
    proofState s (.called target n msg (.reverted reason)) = some s ∧
    proofState s (.called target n msg .unresolved) = none := by
  obtain ⟨negative, reverted, unknown⟩ :=
    AdapterSource.rollback s.view.verified n target msg reason
  unfold proofState
  rewrite [negative, reverted, unknown]
  exact ⟨rfl, rfl, rfl⟩

theorem proof_effect (s : Store) (n : Scalar) :
    (setVerified s n).view.verified = n ∧
    (setVerified s n).view.committed = s.view.committed ∧
    (setVerified s n).view.cached = s.view.cached ∧
    (setVerified s n).version = s.version ∧
    (setVerified s n).upgradeBatch = s.upgradeBatch := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Before imposing live consistency, allow either completed answer,
a failed callback observation or an inactive hook. -/
theorem proof_lookup {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    {g : GuestInput.Data} {batch : Batch} {code : AdapterSource.Code}
    (link : linked a t = some p) (bound : HistoryRead.batchOK g t batch = true)
    (image : code t.addresses.adapter = some (runtime key)) (nz : receiptId batch ≠ zero)
    (c : Capture) (tx : Context) (xs : Calls) :
    let s := committed a.setup p
    proofState s (evaluate code (observed c tx xs) (site s.view t)) =
      (if tx.active then SourceReads.query c (prior tx)
        (NativeChain.Boundary.typed (receiptId batch)) xs else none).map
        (fun hit => if hit then setVerified s (wide t.pending.number) else s) := by
  intro s
  have run := normal_execution (linked_ready link) bound image c tx xs
  rw [SourceDecision.adapter_direct c (prior tx) tx.active batch xs nz] at run
  let ans : Option Bool := if tx.active then SourceReads.query c (prior tx)
    (NativeChain.Boundary.typed (receiptId batch)) xs else none
  rw [proofState, run, post]
  change (ans.map (fun hit => if hit then wide t.pending.number else s.view.verified)).map
    (setVerified s) = ans.map (fun hit => if hit then setVerified s (wide t.pending.number) else s)
  cases ans with
  | none => rfl
  | some b => cases b <;> rfl

/-- An observed EVM call returning zero bytes differs both from a
completed missing index key and from missing evidence of the call. -/
theorem empty_reply (q : Hash) :
    AdapterSource.indexReturn q (.returned []) = .reverted [] :=
  AdapterSource.short_receipt q (by decide : ([] : Buf).length < 32)

section Joined

variable {U B K A D : Type} {bits : Nat} {env : V33.NativeRoute.History.Policy}
  {book : SourceHistory.Book} {a : SourceHistory.Record} {fork : Option Nat}
  {r : SourceWire.Request} {v : SourceWire.Decoded} {log : SourceReadback.Log}
  {qs : List (Command U)} {b : Bound U} {m : Engine B K A}
  {ev : Evidence D} {c : Capture} {db : Index} {row : SubmissionBinding.Row U D}
  {attempt : Attempt} {pkt : Packet} {obs : Observations}
variable [DecidableEq U]

/-- Complete join. No registration, firstReads, access, cached value,
counter bound, batch number, successful verifier return or callback
completeness hypothesis. The link checks only commit and sender data. -/
theorem commit_to_prove (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row))
    (link : linked attempt row.observed.call = some pkt) (xs : Calls) :
    let x := atHistory b m ev
    let t := row.observed.call
    let s := committed attempt.setup pkt
    commitState attempt = some s ∧ s.view.committed = 1 ∧ s.view.verified = 0 ∧
    wide t.pending.number = 1 ∧
    proofState s (evaluate (ev.provider.code (selected x.ctx)) (observed c x.ctx xs)
      (site s.view t)) =
      (SourceReads.parentQuery c b m ev xs).map (fun hit => if hit then setVerified s 1 else s) := by
  intro x t s
  obtain ⟨reg, reads, gate, fresh, limit⟩ := linked_reads link
  obtain ⟨before, one, effect⟩ :=
    first_wire_post width parsed live reg reads gate fresh limit xs
  have eq := (SourceWire.callback_eq parsed live xs).trans (SourceDecision.read_eq live xs)
  rw [eq] at effect
  obtain ⟨persisted, count, _⟩ := linked_writes link
  refine ⟨persisted, count, before, one, ?_⟩
  unfold proofState
  rw [effect]
  cases SourceReads.parentQuery c b m ev xs with
  | none => rfl
  | some hit =>
    cases hit with
    | true => rfl
    | false =>
      change some (setVerified s 0) = some s
      have keep : setVerified s s.view.verified = s := rfl
      exact congrArg some ((congrArg (setVerified s) before.symm).trans keep)

theorem no_callbacks (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row))
    (link : linked attempt row.observed.call = some pkt) :
    let x := atHistory b m ev
    let s := committed attempt.setup pkt
    proofState s (evaluate (ev.provider.code (selected x.ctx)) (observed c x.ctx [])
      (site s.view row.observed.call)) = none := by
  intro x s
  have absent : SourceReads.parentQuery c b m ev [] = none := rfl
  exact (commit_to_prove width parsed live link []).2.2.2.2.trans
    (congrArg (Option.map (fun hit : Bool => if hit then setVerified s 1 else s)) absent)

theorem complete_read (width : 32 ≤ bits)
    (parsed : SourceWire.inspect fork book a r = some v)
    (live : SourceLiveIndex.check bits env book a c log qs b m ev = some (db, row))
    (link : linked attempt row.observed.call = some pkt)
    (raw : SourceReads.collect obs = some c) (xs : Calls)
    (done : (SourceReads.parentQuery c b m ev xs).isSome = true) :
    let x := atHistory b m ev
    let s := committed attempt.setup pkt
    proofState s (evaluate (ev.provider.code (selected x.ctx)) (observed c x.ctx xs)
      (site s.view row.observed.call)) = some (setVerified s 1) := by
  intro x s
  have hit := (SourceReads.witnessed (SourceReads.check_iff.mpr ⟨raw, live, done⟩)).2.2
  have step := (commit_to_prove width parsed live link xs).2.2.2.2
  rw [hit] at step
  exact step

end Joined

/-! ## Explicit batch rollback, distinct from a transaction failure

Executor.sol 309-315, ZKChainBase.sol 148-160 and 314-335.
Direct revertBatchesSharedBridge does not erase storedBatchHashes.
It resets the precommitment and clamps the verified counter.
In particular slot one is still readable. If the same pending
batch is replayed without recommit the counter rejects it.
-/

def canRevert (ctm : Address) (s : Store) (n : Scalar) : Bool :=
  decide (s.view.lock = 1 ∧
    (s.view.validators s.view.sender = true ∨ s.view.sender = ctm) ∧
    s.view.priority = false ∧ s.view.settlement = 0 ∧
    n ≤ s.view.committed ∧ s.executed ≤ n)

def reduceTo (s : Store) (n : Scalar) : Store :=
  { s with
    view := { s.view with
      committed := n
      verified := if n < s.view.verified then n else s.view.verified }
    precommitment := 1
    upgradeBatch := if n < s.upgradeBatch then 0 else s.upgradeBatch }

def revertThrough (z : Setup) (operator : Address) (s : Store) (n : Scalar) : Bool × Store :=
  if z.roles z.diamond .revertBatch operator && canRevert z.manager s n then
    (true, reduceTo s n)
  else (false, s)

theorem revert_declined (z : Setup) (operator : Address) (s : Store) (n : Scalar)
    (bad : z.roles z.diamond .revertBatch operator = false ∨
      canRevert z.manager s n = false) :
    revertThrough z operator s n = (false, s) := by
  have denied : ¬ (z.roles z.diamond .revertBatch operator && canRevert z.manager s n) = true := by
    intro both
    obtain ⟨role, allowed⟩ := Bool.and_eq_true_iff.mp both
    rcases bad with no | no
    · rw [no] at role; contradiction
    · rw [no] at allowed; contradiction
  rw [revertThrough, ite_eq_right denied]

theorem reduce_zero (s : Store) :
    (reduceTo s 0).view.verified = 0 ∧ (reduceTo s 0).view.committed = 0 ∧
    (reduceTo s 0).view.cached = s.view.cached ∧ (reduceTo s 0).upgradeBatch = 0 ∧
    (reduceTo s 0).upgrade = s.upgrade ∧ (reduceTo s 0).precommitment = 1 ∧
    (reduceTo s 0).executed = s.executed := by
  have clipped (x : Scalar) : (if (0 : Scalar) < x then 0 else x) = 0 := by
    split
    · rfl
    · rename_i h
      apply BitVec.toNat_inj.mp
      change ¬ 0 < x.toNat at h
      change x.toNat = 0
      omega
  exact ⟨clipped s.view.verified, rfl, rfl, clipped s.upgradeBatch, rfl, rfl, rfl⟩

/-- State after either completed proof outcome, before execute. -/
def proved (z : Setup) (p : Packet) (hit : Bool) : Store :=
  if hit then setVerified (committed z p) 1 else committed z p

theorem can_revert_first (z : Setup) (p : Packet) (hit : Bool) :
    canRevert z.manager (proved z p hit) 0 = true := by
  have valid : (initialView z).validators z.timelock = true := by
    change decide (z.timelock = z.timelock) = true
    exact decide_eq_true rfl
  have le : (0 : Scalar) ≤ 1 := by decide
  cases hit <;> unfold canRevert <;>
    exact decide_eq_true ⟨rfl, Or.inl valid, rfl, rfl, le, (by decide : (0 : Scalar) ≤ 0)⟩

theorem revert_first (z : Setup) (p : Packet) (hit : Bool) (op : Address)
    (role : z.roles z.diamond .revertBatch op = true) :
    revertThrough z op (proved z p hit) 0 = (true, reduceTo (proved z p hit) 0) := by
  have gate := Bool.and_eq_true_iff.mpr ⟨role, can_revert_first z p hit⟩
  rw [revertThrough, ite_eq_left gate]

theorem stale_schedule (s : AdapterSource.State) (old next : Stored)
    (before : s.verified = 0) (count : s.committed = 0)
    (prev : s.cached 0 = (ofStored old).digest)
    (stale : s.cached 1 = (ofStored next).digest) :
    AdapterSource.schedule s (AdapterSource.single old next) =
      .stopped .aboveCommitted := by
  have last : AdapterSource.previous s (AdapterSource.single old next).prev = true := by
    unfold AdapterSource.previous
    exact decide_eq_true (Or.inl ((congrArg s.cached before).trans prev))
  have cur : AdapterSource.current s s.verified (AdapterSource.single old next).batches =
      some 1 := by
    change AdapterSource.current s s.verified [ofStored next] = some 1
    have one : s.verified + 1 = 1 :=
      (congrArg (fun i : Scalar => i + 1) before).trans (by decide : (0 : Scalar) + 1 = 1)
    rw [AdapterSource.current, one, ite_eq_left stale, AdapterSource.current]
  have above : ¬ (1 : Scalar) ≤ s.committed := by rw [count]; decide
  rw [AdapterSource.schedule, ite_eq_left last, cur]
  change (if ¬ (1 : Scalar) ≤ s.committed then AdapterSource.Phase.stopped .aboveCommitted
    else if s.os = false ∧ (AdapterSource.single old next).batches.length ≠ 1 then .stopped .oneBatch
    else .send s.verifier 1
      (AdapterSource.inputs s (ofStored old) [ofStored next]) []) = _
  exact ite_eq_left above

theorem stale_replay {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    (link : linked a t = some p) (hit : Bool)
    (op : Address) (role : a.setup.roles a.setup.diamond .revertBatch op = true) :
    let oldState := proved a.setup p hit
    let rolled := reduceTo oldState 0
    let d := t.addresses.diamond
    let next := intoStored t.pending
    revertThrough a.setup op oldState 0 = (true, rolled) ∧
    rolled.view.cached 1 = (ofStored next).digest ∧
    AdapterSource.enter rolled.view d (wide next.number) (wide next.number)
      (proveCall d t.old next) = .stopped .aboveCommitted := by
  intro oldState rolled d next
  obtain ⟨before, count, _, _⟩ := reduce_zero oldState
  obtain ⟨reg, reads, gate, current, _⟩ := linked_reads link
  obtain ⟨_, _, _, _, priorSlot⟩ := AdapterSource.first_fields (t := t) reg reads
  have old : rolled.view.cached 0 = (ofStored t.old).digest := by
    cases hit <;> exact priorSlot
  have stale : rolled.view.cached 1 = (ofStored next).digest := by
    cases hit <;> exact current
  have entry : access rolled.view = none := by
    cases hit <;> exact gate
  refine ⟨revert_first a.setup p hit op role, stale, ?_⟩
  rw [AdapterSource.single_entry, entry]
  exact stale_schedule rolled.view t.old next before count old stale

/-! ## Missing precompile observations

SourceReads.parentQuery distinguishes an observed index miss from a
missing callback. At the ABI boundary a successful low-level return
of no bytes instead fails the bytes32 decoder. A real subcall revert
bubbles its data. Neither is turned into an observed index miss.
-/

def finalProof (s : Store) (result : AdapterSource.Result) (survives : Bool) : Option Store :=
  if survives then proofState s result else some s

theorem proof_rollback (s : Store) (result : AdapterSource.Result) :
    finalProof s result false = some s := rfl

theorem issued_receipt (k q : Hash) (xs ys : Scalars) (call : AdapterSource.Static)
    (ask : AdapterSource.request k xs ys = some q) :
    AdapterSource.runArgs k xs ys call =
      AdapterSource.indexReturn q (call 0x67 (V33.NativeRoute.query q)) := by
  rw [AdapterSource.runArgs, ask]
  exact congrArg (fun arg => AdapterSource.indexReturn q (call 0x67 arg))
    (V33.NativeRoute.Finalized.selector_arg q)

theorem receipt_for_statement (k statement q : Hash) (call : AdapterSource.Static)
    (digest : q = keccak (List.ofFn k ++ List.ofFn statement)) (nz : q ≠ zero) :
    AdapterSource.run k (direct statement) call =
      AdapterSource.indexReturn q (call 0x67 (V33.NativeRoute.query q)) := by
  have ask : AdapterSource.request k [uint statement] [] = some q := by
    apply AdapterSource.request_iff.mpr
    refine ⟨uint statement, rfl, rfl, ?_, nz⟩
    rw [V33.NativeRoute.abiWords, uint_bytes]
    exact digest
  exact (AdapterSource.run_decoded k call (AdapterSource.verify_direct statement)).trans
    (issued_receipt k q [uint statement] [] call ask)

theorem receipt_call (batch : Batch) (call : AdapterSource.Static)
    (nz : receiptId batch ≠ zero) :
    AdapterSource.run key (direct (outputStatement batch)) call =
      AdapterSource.indexReturn (receiptId batch)
        (call 0x67 (V33.NativeRoute.query (receiptId batch))) := by
  exact receipt_for_statement key (outputStatement batch) (receiptId batch) call rfl nz

theorem receipt_failure {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    {g : GuestInput.Data} {batch : Batch} {code : AdapterSource.Code}
    (link : linked a t = some p) (bound : HistoryRead.batchOK g t batch = true)
    (image : code t.addresses.adapter = some (runtime key)) (nz : receiptId batch ≠ zero)
    (call : AdapterSource.Static) (reason : Buf)
    (fail : AdapterSource.indexReturn (receiptId batch)
      (call 0x67 (V33.NativeRoute.query (receiptId batch))) = .reverted reason) :
    let s := committed a.setup p
    proofState s (evaluate code call (site s.view t)) = some s := by
  intro s
  have framed := (AdapterSource.normal_site (linked_ready link) bound).1
  rw [framed, evaluate, image, Option.bind_some, AdapterSource.release_image.1]
  change proofState s (.called t.addresses.adapter (wide t.pending.number)
    (direct (outputStatement batch)) (AdapterSource.run key (direct (outputStatement batch)) call)) = _
  rw [receipt_call batch call nz, fail]
  exact (retain_proof s (wide t.pending.number) t.addresses.adapter
    (direct (outputStatement batch)) reason).2.1

theorem missing_code_return {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    {g : GuestInput.Data} {batch : Batch} {code : AdapterSource.Code}
    (link : linked a t = some p) (bound : HistoryRead.batchOK g t batch = true)
    (image : code t.addresses.adapter = some (runtime key)) (nz : receiptId batch ≠ zero)
    (call : AdapterSource.Static)
    (noBytes : call 0x67 (V33.NativeRoute.query (receiptId batch)) = .returned []) :
    let s := committed a.setup p
    proofState s (evaluate code call (site s.view t)) = some s := by
  intro s
  apply receipt_failure link bound image nz call []
  rw [noBytes, empty_reply]

/-! ## Existing Core rollback and the adapter return word

A negative control at the two different interfaces. Core compares a
33-byte tagged value and keeps the entire old metadata map on the
failed present occurrence, even in a mixed list. The Solidity adapter
compares the first raw 32 bytes. No transfer of the Core result into
the 0x67 map is assumed. In particular this does not say that the
archive was the first commit or that a node returned this word.
-/

theorem wrong_word {q w : Hash}
    (ne : NativeChain.Boundary.typed q ≠ NativeChain.Boundary.typed w) (tail : Buf) :
    AdapterSource.indexReturn q (.returned (List.ofFn w ++ tail)) =
      .returned (boolWord false) := by
  have mismatch : List.ofFn w ≠ List.ofFn q := by
    intro eq
    exact ne (congrArg NativeChain.Boundary.typed (NativeChain.Boundary.ofFn_eq eq).symm)
  rw [AdapterSource.receipt_word q (w := List.ofFn w) List.length_ofFn tail,
    decide_eq_false mismatch]

theorem archive_rollback (c : CoreResult.Context) (db : CoreResult.Store)
    (xs : List CoreResult.Claim) (x : CoreResult.Claim) (mem : x ∈ xs)
    (present : x.wire ≠ []) (path : x.path = .joined)
    (tag : x.tag = CoreReceiptControl.exchanged)
    {f : ReleaseStream.Files} {d : ReleaseStream.Report}
    (read : ReleaseStream.check x.wire f = some d)
    (bank : f.registers = ReleaseBinding.ercRegisters) (counts : f.counts = CoreResult.archiveCounts)
    (tail : Buf) :
    f.carrier = CoreReceiptControl.archived ∧ ReleaseStream.release x.wire f = none ∧
    CoreResult.verdict c xs ≠ .valid ∧ CoreResult.retain c db xs = db ∧
    AdapterSource.indexReturn x.receipt
      (.returned (List.ofFn (keccak CoreResult.archiveBytes) ++ tail)) =
        .returned (boolWord false) := by
  obtain ⟨original, bad, off⟩ := CoreReceiptControl.compare_file read bank counts
  have failed : CoreResult.check x.path x.wire x.tag = false := by
    rw [path, tag]
    exact bad
  obtain ⟨no, kept⟩ := CoreResult.rollback c db xs x mem present failed
  refine ⟨original, off, no, kept, wrong_word (q := x.receipt) (w := keccak CoreResult.archiveBytes) ?_ tail⟩
  intro eq
  exact CoreReceiptControl.control_ids.2.2
    (tag.symm.trans (eq.trans CoreReceiptControl.control_ids.1))

/-- Only the observed low-level word matters here. In particular
Core's metadata retention alone cannot supply the call observation. -/
theorem wrong_receipt_retains {a : Attempt} {t : HistoryRead.Runtime} {p : Packet}
    {g : GuestInput.Data} {batch : Batch} {code : AdapterSource.Code}
    (link : linked a t = some p) (bound : HistoryRead.batchOK g t batch = true)
    (image : code t.addresses.adapter = some (runtime key)) (nz : receiptId batch ≠ zero)
    (call : AdapterSource.Static) {w : Hash} (tail : Buf)
    (ne : NativeChain.Boundary.typed (receiptId batch) ≠ NativeChain.Boundary.typed w)
    (ans : call 0x67 (V33.NativeRoute.query (receiptId batch)) = .returned (List.ofFn w ++ tail)) :
    let s := committed a.setup p
    proofState s (evaluate code call (site s.view t)) = some s := by
  intro s
  have framed := (AdapterSource.normal_site (linked_ready link) bound).1
  rw [framed, evaluate, image, Option.bind_some, AdapterSource.release_image.1]
  change proofState s (.called t.addresses.adapter (wide t.pending.number)
    (direct (outputStatement batch)) (AdapterSource.run key (direct (outputStatement batch)) call)) = _
  rw [receipt_call batch call nz, ans, wrong_word ne tail]
  exact (retain_proof s (wide t.pending.number) t.addresses.adapter
    (direct (outputStatement batch)) []).1

/-! ## Reproducible controls

Synthetic input values below exercise the pinned constructors.
Neither the mock DA echo nor the local addresses describe a deployment.
No Core observation or claim of independently successful release.
The Runtime fields outside this storage slice are empty. In particular
the positive link control is not a SourceLiveIndex or SourceWire check.

Using cast abi-encode with the exact ICommitter types and prefix 04,
the payload SHA-256 is
f5f17a594e9fd006fa348b2cfc1b74b9889a8d218280fed33886b3291f112e14.
The L2CanonicalTransaction SHA-256 is
8014a8f138e495168459720896808640d00c92a0fedbb6143042a8225e752651.
-/

def testArgs : GenesisArgs := ⟨14, [0xaa, 0xbb], [0xcc]⟩

def testConfig : Setup where
  inputs := AdapterSource.releaseInputs 2 3 []
  args := testArgs
  table := fun _ => 0
  deadlines := fun _ => 0
  chain := 5757
  diamond := 1
  adapter := 2
  manager := 4
  admin := 5
  bridge := 6
  bridgeDiamond := 1
  configuredChain := none
  baseToken := 1
  validium := false
  nominator := 1
  denominator := 1
  asset := 7
  timelock := 8
  permissionless := 9
  osImmutable := true
  daValidator := 10
  daCodeHash := word 0xd95fb52bfeda364dfea70b4671663629bdaa7bc8b1aedc965e3729ec8d0b9b85
  senderAdmin := 5
  pairAllowed := true
  permanent := false
  permanentAllowed := false
  commitOp := 11
  proveOp := 12
  executeOp := 13
  ethOp := 15
  roles := fun _ _ _ => false

def testSetup := addOperators testConfig

def testOld : Stored :=
  ⟨0, AdapterSource.hashWord releaseRoot.toNat, 0, keccak [], zero, zero, AdapterSource.hashWord 1⟩

def testPending : Pending :=
  ⟨1, AdapterSource.hashWord 23, 300000, 300001,
    AdapterSource.hashWord 0xbeced09521047d05b8960b7e7bcc1d1292cf3e4b2a6b63f48335cbde5f7545d2,
    2, 3, AdapterSource.hashWord 4, AdapterSource.hashWord 6,
    some (AdapterSource.hashWord 0x5b7ee1faed59ad2ccfe73b7a79a51aaf401f9f46a0e4ff8d70600b139b21689a),
    AdapterSource.hashWord 5⟩

def testRuntime : HistoryRead.Runtime :=
  ⟨1, 1, 1, [], testOld, testPending, ⟨1, 2⟩,
    proveCall 1 testOld (intoStored testPending), [], [], []⟩

/-- Construct the commit input separately from testPending. -/
def testEntry : Entry :=
  ⟨1, 23, 2, 3, 4, 5, 6, 5, uint (keccak (word 42)),
    300000, 1, 300001, 2, 5757, word 42, 57⟩

def testPacket : Packet := ⟨genesisInfo releaseRoot, testEntry⟩

def testSubmission : Submission :=
  ⟨1, 11, 1, 1, encodeCommit testOld testEntry, 300002, [echoed (word 42)]⟩

def testAttempt : Attempt := ⟨testSetup, testSubmission, true, 12⟩

def testWritten := committed testSetup testPacket

def testRolled := reduceTo (setVerified testWritten 1) 0

def testCommit (r : Submission) := commit testSetup (freshStore testSetup) r

#guard gasCheck 1799475
#guard !(gasCheck 1799476)
#guard (genesisCall testArgs).length == 292
#guard (upgradeData testArgs).length == 420
#guard (upgradeBytes testArgs).length == 1248
#guard List.ofFn (upgradeHash testArgs) ==
  word 0x5b7ee1faed59ad2ccfe73b7a79a51aaf401f9f46a0e4ff8d70600b139b21689a
#guard setupOK testSetup
#guard !(setupOK { testSetup with bridgeDiamond := 2 })
#guard !(setupOK { testSetup with nominator := 2^128 + 1 })
#guard !(setupOK { testSetup with validium := true })
#guard !(testConfig.roles 1 .commit 11)
#guard testSetup.roles 1 .commit 11
#guard testSetup.roles 1 .prove 12
#guard testSetup.roles 1 .revertBatch 15
#guard !(testSetup.roles 2 .commit 11)
#guard (initStore { testSetup with osImmutable := false }).isNone
#guard (initStore { testSetup with timelock := 0 }).isNone
#guard testSubmission.payload.length == 961
#guard List.ofFn (keccak testSubmission.payload) ==
  word 0x10e78378288a25bf73fc2ae3ca7690412b5743c69101b46a1779a39413e064f8
#guard decide (parseCommit testSubmission.payload = some testPacket)
#guard (parseCommit (testSubmission.payload.take 960)).isNone
#guard (parseCommit (1 :: testSubmission.payload.tail)).isNone
#guard decide (testCommit testSubmission = .applied testPacket)
#guard decide (linked testAttempt testRuntime = some testPacket)
#guard firstReads testWritten.view testRuntime testSetup.reg
#guard ready testWritten.view testRuntime
#guard (output testEntry (upgradeHash testArgs)).length == 304
#guard List.ofFn (keccak (output testEntry (upgradeHash testArgs))) ==
  word 0xf4a9d7a9620ed029fdac5fe21d8df7f8d7328410bedfd6927b53456f5c3930ae
#guard testWritten.view.cached 0 == releaseZero
#guard testWritten.view.cached 1 ==
  word 0x9df70a209295375f156886eb8e61ae6eaeec54317679f54854b9e5e595c7051a
#guard testWritten.upgradeBatch == 1
#guard (body (record testEntry (upgradeHash testArgs)).words).length == 288
#guard testWritten.view.verified == 0
#guard testWritten.view.committed == 1
#guard decide (testCommit { testSubmission with lo := 0 } = .failed .bounds)
#guard decide (testCommit { testSubmission with now := 1 } = .failed .arithmetic)
#guard decide (testCommit { testSubmission with now := 700000 } = .failed .tooOld)
#guard decide (testCommit { testSubmission with payload := [] } = .failed .empty)
#guard decide (testCommit { testSubmission with payload := [1] } = .failed .wrongEncoding)
#guard decide (testCommit { testSubmission with payload := [4] } = .failed .shortHead)
#guard decide (testCommit { testSubmission with payload := testSubmission.payload.take 960 } = .unknown)
#guard decide (testCommit { testSubmission with calls := [] } = .unknown)
#guard decide (testCommit { testSubmission with calls :=
  [⟨0x63, 1400, word 42, .returned (word 0)⟩] } = .failed .daResponse)
#guard decide (testCommit { testSubmission with calls :=
  [⟨0x63, 1400, word 42, .reverted []⟩] } = .failed .daRevert)
#guard decide (testCommit { testSubmission with payload := (encodeCommit testOld { testEntry with lastBlock := 0 }) } = .failed .blockRange)
#guard decide (walk [word 42, word 42] [echoed (word 42), echoed (word 42)] = .ok)
#guard decide (walk [word 42, word 1] [echoed (word 1), echoed (word 42)] = .unknown)
#guard decide (commit testSetup { (freshStore testSetup) with deadlines := fun _ => 0 }
  testSubmission = .failed .expired)
#guard decide (commit { testSetup with roles := fun _ _ _ => false } (freshStore testSetup)
  testSubmission = .failed .role)
#guard (linked { testAttempt with prover := 11 } testRuntime).isNone
#guard (linked testAttempt { testRuntime with pending := { testPending with upgrade := none } }).isNone
#guard (commitState { testAttempt with survives := false }).map
  (fun s => (s.view.committed, s.upgradeBatch)) == some (0, 0)
#guard testRolled.view.cached 1 == testWritten.view.cached 1
#guard testRolled.view.verified == 0
#guard testRolled.view.committed == 0
#guard testRolled.upgradeBatch == 0
#guard decide (site testRolled.view testRuntime = .stopped .aboveCommitted)
#guard decide (commit testSetup testRolled testSubmission = .applied testPacket)
#guard !(canRevert testSetup.manager { testWritten with executed := 1 } 0)
#guard !(revertThrough testSetup 12 testWritten 0).1
#guard (revertThrough testSetup 15 testWritten 0).1
#guard decide (AdapterSource.indexReturn (keccak CoreReceiptControl.withReleaseKey)
  (.returned (List.ofFn (keccak CoreResult.archiveBytes))) = .returned (boolWord false))
#guard decide (AdapterSource.indexReturn (keccak CoreReceiptControl.withReleaseKey)
  (.returned []) = .reverted [])
#guard (proofState testWritten (.called 2 1 [] .unresolved)).isNone
#guard (proofState testWritten (.called 2 1 [] (.reverted []))).map
  (fun s => (s.view.committed, s.view.verified)) == some (1, 0)
#guard (proofState testWritten (.called 2 1 [] (.returned (boolWord false)))).map
  (fun s => (s.view.committed, s.view.verified)) == some (1, 0)
#guard (proofState testWritten (.called 2 1 [] (.returned (boolWord true)))).map
  (fun s => (s.view.committed, s.view.verified)) == some (1, 1)

/-!
Interpretation and remaining evidence

The 29 imports at the top are the complete direct module list. Use the
three round103 blobs specified in the header with the other imports
from the stated PR pin. AdapterSource.first_wire_post is consumed by
commit_to_prove. SourceWire.callback_eq and SourceDecision.read_eq
give the same ordered parent query. Only complete_read adds collect
and terminal completion. No theorem here supplies independent sender
or database evidence from the consistency of these checks.

Era locations in addition to those cited above, under l1-contracts:
* deploy-scripts/ctm/SyscoinDirect5757.sol 50-59 and
  RegisterZKChain.s.sol 168-170,183-229,411-501. Chain and token
  inputs are the original TOML words before any narrow conversion.
* contracts/state-transition/chain-deps/StoredBatchHashing.sol 8-29,
  chain-deps/facets/ZKChainBase.sol 89-96,155-160,216-222,235-252
  and chain-deps/facets/Executor.sol 203-301. Version and range are
  commit events. The cached value is the modern nine-word hash.
  Fresh zero gas and full pubdata select the source default config.
* contracts/state-transition/validators/ValidatorTimelock.sol 221-288.
  The separate timestamp mapping is written before forwarding commit.
  The delay check occurs on execute. Neither the timestamp mapping nor
  an execution transition is part of the projected proof reads.

To instantiate a real trace one still needs the following evidence.
* Fresh storage, successful authorized creation and setup, the resolved
  addresses and immutables, successful external initialization calls,
  profile, genesis and code observations, the two force-deployment byte
  strings and CTM deployer from that invocation. addOperators requires
  actual successful broadcasts and relevant admin authority. setupOK
  alone cannot certify those events or every script prerequisite.
* Authentic transaction order, actual forwarded arguments, roles at
  each call, caller, time, layer and DA permissions, ordinary unfrozen
  facets, no intervening writes affecting the projected fields, exact
  ordered 0x63 call outcomes and transaction survival. Prove is a
  separate transaction. finalProof accounts for subsequent rollback.
  Store includes the free-lock view at call boundaries, without transient
  lock state or a physical EVM layout. Noncanonical ABI outside this
  reader, proxy changes, unrelated facets and incomplete setup remain open.
* Actual selected parent, complete storage snapshot and policy, ordered
  0x67 observations, worker and sender provenance and Core's independent
  transaction, omission and connection rules. The archived control is
  conditional on its own input, independently of the synthetic test.
  VM, compiler, resource, binary and host equivalence are external.
  There is no deployment inference, conditioning of the population,
  change in exposure or budget, or cryptographic claim here.
-/

#print axioms GenesisArgs
#print axioms dyn
#print axioms genesisCall
#print axioms upgradeData
#print axioms upgradeBytes
#print axioms upgradeHash
#print axioms gasCheck
#print axioms gas_iff
#print axioms setDeadline
#print axioms activeAt
#print axioms active_initial
#print axioms Role
#print axioms Setup
#print axioms Setup.reg
#print axioms setupOK
#print axioms setup_fields
#print axioms designated
#print axioms addOperators
#print axioms grant_at
#print axioms grants_other
#print axioms split_setup
#print axioms Store
#print axioms initialView
#print axioms freshStore
#print axioms initStore
#print axioms unsupported
#print axioms init_access
#print axioms init_slot
#print axioms init_version
#print axioms Entry
#print axioms Packet
#print axioms narrow
#print axioms commitHead
#print axioms readHead
#print axioms read_head
#print axioms readEntry
#print axioms parseCommit
#print axioms encodeCommit
#print axioms read_entry
#print axioms parse_encoded
#print axioms wrong_tag
#print axioms Call63
#print axioms references
#print axioms echoed
#print axioms DAResult
#print axioms walk
#print axioms walk_exact
#print axioms daCheck
#print axioms da_exact
#print axioms applies
#print axioms usedUpgrade
#print axioms first_upgrade
#print axioms output
#print axioms record
#print axioms Events
#print axioms events
#print axioms put
#print axioms put_at
#print axioms put_other
#print axioms publish
#print axioms publish_effect
#print axioms access_publish
#print axioms Submission
#print axioms Cause
#print axioms Outcome
#print axioms finishCommit
#print axioms afterDA
#print axioms admitPacket
#print axioms decodeAttempt
#print axioms commit
#print axioms finalize
#print axioms retain
#print axioms emitted
#print axioms failed_commit
#print axioms outer_rollback
#print axioms no_setup_state
#print axioms finish_only
#print axioms after_da_only
#print axioms admit_only
#print axioms decoded_only
#print axioms commit_only
#print axioms finalized_only
#print axioms projectEntry
#print axioms output_bytes
#print axioms record_eq
#print axioms old_bytes
#print axioms agree
#print axioms agree_parts
#print axioms Attempt
#print axioms outcomeOf
#print axioms commitState
#print axioms proverOK
#print axioms linked
#print axioms linked_iff
#print axioms committed
#print axioms state_written
#print axioms state_retained
#print axioms role_denied
#print axioms linked_source
#print axioms excludes_ne
#print axioms walk_echo
#print axioms da_from_bytes
#print axioms finish_normal
#print axioms commit_first
#print axioms link_from_fields
#print axioms committed_zero
#print axioms committed_access
#print axioms linked_writes
#print axioms linked_reads
#print axioms linked_ready
#print axioms setVerified
#print axioms proofState
#print axioms retain_proof
#print axioms proof_effect
#print axioms proof_lookup
#print axioms empty_reply
#print axioms commit_to_prove
#print axioms no_callbacks
#print axioms complete_read
#print axioms canRevert
#print axioms reduceTo
#print axioms revertThrough
#print axioms revert_declined
#print axioms reduce_zero
#print axioms proved
#print axioms can_revert_first
#print axioms revert_first
#print axioms stale_schedule
#print axioms stale_replay
#print axioms finalProof
#print axioms proof_rollback
#print axioms issued_receipt
#print axioms receipt_for_statement
#print axioms receipt_call
#print axioms receipt_failure
#print axioms missing_code_return
#print axioms wrong_word
#print axioms archive_rollback
#print axioms wrong_receipt_retains
#print axioms testArgs
#print axioms testConfig
#print axioms testSetup
#print axioms testOld
#print axioms testPending
#print axioms testRuntime
#print axioms testEntry
#print axioms testPacket
#print axioms testSubmission
#print axioms testAttempt
#print axioms testWritten
#print axioms testRolled
#print axioms testCommit

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.AdapterCommit
