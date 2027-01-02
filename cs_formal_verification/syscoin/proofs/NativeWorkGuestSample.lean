import NativeWorkHistoryProjection

/-! Decode the independent one-block output and input preimages. An
agreement with the output registers is a boundary check. Successful
guest execution still requires the computation between the two cuts. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestSample
open V33.Guest
open NativeChain.Boundary (Hash)
open V33.Guest.Boot (InputExecution)
open V33.Guest.Exit (fullOutput)
open V33.Guest.Metadata (Fields wireTime)
open RV (Word)
open HistoryProjection (inspect inspect_sound)
attribute [local irreducible] inspect outputBytes inputBytes out

def digest (bs : Buf) (start : Nat) : Hash :=
  fun i => bs[start+i.val]?.getD 0

def field (n start : Nat) (bs : Buf) : BitVec (8*n) :=
  BitVec.ofNat (8*n) (number ((bs.drop start).take n))

/-- Offsets refer to the two independent Rust preimages. Re-encoding
also compares the configuration, scheme, settlement ID and output hash. -/
def extract (p q : Buf) : Batch where
  prior := digest p 0
  next := digest p 32
  firstTime := field 8 0 q
  lastTime := field 8 8 q
  da := digest q 48
  countL1 := field 32 80 q
  countL2 := field 32 112 q
  priority := digest q 144
  logs := digest q 176
  upgrade := digest q 208
  interop := digest q 240

structure Input where
  tape : Buf
  preimage : Buf
  fields : Buf
  host : Buf
  registers : Buf

structure Report where
  b : Batch
  f : Fields
  rest : List Word

def check (image : ByteArray) (a : Input) : Option Report := do
  let (f,rest) ← inspect image a.tape
  let b := extract a.preimage a.fields
  if out b = a.fields ∧ inputBytes b = a.preimage ∧ outputBytes b = a.host ∧
     a.registers = a.host ∧ b.firstTime = wireTime f ∧ b.lastTime = wireTime f then
    some ⟨b,f,rest⟩
  else none

variable {image text : ByteArray} {a : Input} {x : Report}

theorem exact_data (ok : check image a = some x) :
    inspect image a.tape = some (x.f,x.rest) ∧
    out x.b = a.fields ∧ inputBytes x.b = a.preimage ∧
    outputBytes x.b = a.host ∧ a.registers = a.host ∧
    x.b.firstTime = wireTime x.f ∧ x.b.lastTime = wireTime x.f := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨f,r,h,k⟩ := ok
  split at k
  · next fields =>
    cases Option.some.inj k
    exact ⟨h,fields⟩
  contradiction

theorem unique (ok : check image a = some x) (other : Batch)
    (p : inputBytes other = a.preimage) (q : out other = a.fields) : x.b = other := by
  obtain ⟨_,u,v,_⟩ := exact_data ok
  rw [inputBytes_eq] at p v
  obtain ⟨prior,last,_⟩ := public_eq keccak x.b other (v.trans p.symm)
  exact encoded_eq _ _ prior last (u.trans q.symm)

theorem machine_fields (ok : check image a = some x) :
    List.ofFn (Metadata.projected (Boot.afterHeader image (Metadata.reply x.f x.rest))
      (Metadata.afterFields image x.f x.rest) x.b) = a.registers := by
  obtain ⟨h,_,_,host,reg,t,u⟩ := exact_data ok
  have img := (inspect_sound h).1
  simp only [HistoryProjection.imageOK,Bool.and_eq_true] at img
  rw [Metadata.matched img.1.1.1.1.1.1 x.f x.rest x.b t u,← outputBytes_eq,host,reg]

theorem remainder (ok : check image a = some x)
    (inv : V33.Group4.Guest.accepts image text) (budget : Nat) :
    NC4.Sparse.bytesOf (HistoryProjection.checkpoint image x.f x.rest).input = a.tape.drop 8388 ∧
    (InputExecution image text budget a.tape x.b ↔
      ∃ k u, 86708+k ≤ budget ∧ Exit.run k (HistoryProjection.checkpoint image x.f x.rest) =
        some u ∧ fullOutput u x.b) :=
  HistoryProjection.residual (exact_data ok).1 inv

#print axioms exact_data
#print axioms unique
#print axioms machine_fields
#print axioms remainder

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestSample
