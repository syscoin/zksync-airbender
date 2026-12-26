import GuestValid
import GuestSource

/-!
SYSCOIN. Conditional connection to the existing NC4 receipt model.
The unproved semantic extraction and verification-origin premises are
explicit. There is no lemma deriving them from an accepted proof here.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
namespace V33.Guest.Exit
open NativeChain NativeChain.Boundary NC4

/-- The caller supplies independently sourced bytes and a CPU result,
rather than an unspecified predicate for what the guest should mean. -/
structure Job where
  batch : Batch
  statement : Buf
  cpu : List RV.Word
  receipt : Buf

def Job.matches (j : Job) : Prop :=
  j.statement = List.ofFn (outputStatement j.batch) ∧
  j.cpu = List.ofFn (regs (outputStatement j.batch)) ++ List.ofFn blank ∧
  j.receipt = typed (receiptId j.batch)

def successPC (s : RV.State) : Bool :=
  s.pc == halt && match RV.decode (RV.read s.rom s.pc 4) with
    | some (.jal r off) => r == 0 && off == 0
    | _ => false

theorem successPC_iff (s : RV.State) : successPC s ↔ stopped s := by
  unfold successPC stopped
  cases RV.decode (RV.read s.rom s.pc 4) with
  | none => simp
  | some i => cases i <;> simp

/-- Check the actual architectural result, including the empty upper half.
The typed key here is an expected value, independent of any index lookup. -/
def checkOutput (j : Job) (s : RV.State) : Bool :=
  let lo := List.ofFn (result s 10)
  let hi := List.ofFn (result s 18)
  successPC s && j.statement == outputBytes j.batch &&
    j.statement == Sparse.bytesOf lo && hi == List.ofFn blank &&
    j.cpu == lo ++ hi && j.receipt == typed (keccak (List.ofFn key ++ j.statement))

theorem result_of_bytes {x : Hash} {words : Digest}
    (eq : List.ofFn x = Sparse.bytesOf (List.ofFn words)) : words = regs x := by
  have h := congrArg Sparse.wordsOf ((regs_bytes x).trans eq)
  rw [Sparse.words_bytes,Sparse.words_bytes] at h
  exact ofFn_eq (Option.some.inj h).symm

theorem checkOutput_iff (j : Job) (s : RV.State) :
    checkOutput j s ↔ fullOutput s j.batch ∧ j.matches := by
  simp only [checkOutput, Bool.and_eq_true, beq_iff_eq, successPC_iff, outputBytes_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨hp,hd⟩,lo⟩,hi⟩,cpu⟩,id⟩
    have low := result_of_bytes (hd.symm.trans lo)
    have high := ofFn_eq hi
    refine ⟨⟨hp,low,high⟩,hd,?_,?_⟩
    · rw [cpu,low,high]
    · rw [hd] at id
      exact id
  · rintro ⟨⟨hp,lo,hi⟩,hd,cpu,id⟩
    refine ⟨⟨⟨⟨⟨hp,hd⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · rw [lo,regs_bytes,hd]
    · rw [hi]
    · rw [lo,hi,cpu]
    · rw [hd]
      exact id

/-- This executable decision uses exactly the specified number of steps.
The image and budget must be supplied by the release profile. -/
def checkJob (image text : ByteArray) (budget : Nat) (tape : List RV.Word) (j : Job) : Bool :=
  Group4.Guest.accepts image text &&
    ((run budget (boot image tape)).map (checkOutput j)).getD false

theorem extend_output {s : RV.State} {b : Batch} (ok : fullOutput s b) (n : Nat) :
    ∃ t, run n s = some t ∧ fullOutput t b := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl,ok⟩
  | succ n ih =>
    obtain ⟨u,step,pc,registers,rom,_⟩ := stutter s ok.1
    have same (i : Nat) : result u i = result s i := funext fun _ => registers _
    have hu : stopped u := by unfold stopped; rw [pc,rom]; exact ok.1
    obtain ⟨t,r,h⟩ := ih ⟨hu,(same 10).trans ok.2.1,(same 18).trans ok.2.2⟩
    rw [run,step,Option.bind_some]
    exact ⟨t,r,h⟩

/-- One deterministic replay at the bound suffices. It is unnecessary to
supply either a particular stopping time or a separate final-state witness. -/
theorem checkJob_iff (image text : ByteArray) (budget : Nat) (j : Job) :
    (∃ tape, checkJob image text budget tape j = true) ↔
    ValidExecution image text budget j.batch ∧ j.matches := by
  constructor
  · rintro ⟨tape,h⟩
    rw [checkJob,Bool.and_eq_true] at h
    cases hRun : run budget (boot image tape) with
    | none => rw [hRun] at h; exact absurd h.2 (by simp)
    | some t =>
      rw [hRun] at h
      obtain ⟨post,matched⟩ := (checkOutput_iff j t).mp h.2
      exact ⟨⟨h.1,tape,budget,t,le_rfl,hRun,post⟩,matched⟩
  · rintro ⟨⟨ok,tape,n,s,le,r,post⟩,matched⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨t,tail,done⟩ := extend_output post k
    refine ⟨tape,?_⟩
    rw [checkJob,Bool.and_eq_true,run_join r tail]
    exact ⟨ok,(checkOutput_iff j t).mpr ⟨done,matched⟩⟩

#print axioms successPC_iff
#print axioms result_of_bytes
#print axioms checkOutput_iff
#print axioms extend_output
#print axioms checkJob_iff

/-- This is an open proof obligation. It must concern this app image, the
same verified statement, and an independently justified execution budget.
A future computational argument will need appropriate error events. -/
def ExtractPrefix (c : Checks) (app : Digest) (image : ByteArray) (budget : Nat) : Prop :=
  ∀ (l : Layer) (x : Hash), l.program = app → shape .app l →
    c.verified .app l none (regs x) →
    ∃ p : Prefix image x, p.steps + 31 ≤ budget

theorem valid_weaken {image text : ByteArray} {a b : Nat} {batch : Batch}
    (v : ValidExecution image text a batch) (le : a ≤ b) :
    ValidExecution image text b batch := by
  obtain ⟨ok,tape,n,t,hn,r,h⟩ := v
  exact ⟨ok,tape,n,t,hn.trans le,r,h⟩

theorem verified_prefix {c : Checks} {app : Digest} {image text : ByteArray}
    {budget : Nat} {batch : Batch}
    (inventory : Group4.Guest.accepts image text = true)
    (words : atPC (Group4.Guest.rom image) enter 32 = code)
    (extract : ExtractPrefix c app image budget)
    (base : BaseChecked c app (regs (outputStatement batch))) :
    ValidExecution image text budget batch := by
  obtain ⟨l,id,hl,valid⟩ := base
  obtain ⟨p,bound⟩ := extract l (outputStatement batch) id hl valid
  exact valid_weaken (prefix_suffices inventory words p) bound

/-- An adapter echo alone does not supply a checked carrier. Even given the
source, an admitted root, and a matching identifier, the missing and collision
alternatives of NativeReceipt remain. -/
theorem receipt_execution {K : Type} {p : Projection K} {root : K}
    {c : Checks} {app unrolled bridge unified : Digest}
    {cache : Sidecar.Setup.Cache} {plan : Sidecar.Plan Receipt}
    {index : Hash → Hash} {wire : Wire.Bytes} {rec : Sidecar.Receipt Receipt}
    {image text : ByteArray} {budget : Nat} {batch : Batch}
    (hit : adapter keccak index key [outputStatement batch] [])
    (source : checked cache plan keccak wire (typed (index (receiptId batch))) rec)
    (expected : regs key = c.hash (trusted app unrolled bridge unified))
    (admitRoot : p.admitted root) (rootEq : p.receipt root = rec.answer)
    (inventory : Group4.Guest.accepts image text = true)
    (words : atPC (Group4.Guest.rom image) enter 32 = code)
    (extract : ExtractPrefix c app image budget) :
    Different keccak rec.answer (regs key) (regs (outputStatement batch)) ∨
    Missing c p root ∨ Collision c (trusted app unrolled bridge unified) p root ∨
    (ValidExecution image text budget batch ∧ ∃ artifact count,
      Complete c (trusted app unrolled bridge unified) p root artifact count) := by
  have foundHit := (adapter_found keccak index key batch).mp hit
  have same : payload (regs key) (regs (outputStatement batch)) = queryBytes batch :=
    abi_input key (outputStatement batch)
  have fromCore : checked cache plan keccak wire
      (typed (index (keccak (payload (regs key) (regs (outputStatement batch)))))) rec := by
    rw [same]
    exact source
  rcases (indexed foundHit fromCore expected admitRoot rootEq).2 with
    diff | missing | collision | ⟨base,trace⟩
  · exact .inl diff
  · exact .inr (.inl missing)
  · exact .inr (.inr (.inl collision))
  · exact .inr (.inr (.inr ⟨verified_prefix inventory words extract base,trace⟩))

#print axioms valid_weaken
#print axioms verified_prefix
#print axioms receipt_execution
end V33.Guest.Exit
