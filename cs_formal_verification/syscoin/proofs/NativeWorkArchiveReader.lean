import NativeWorkReaderReplay

/-! A successful decode checks the entire wire image against the work
schedule. Parsing untrusted counters alone supplies no evidence. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ArchiveReader
open VerifierReads RetainedEpilogue.Unified
open NC4.Sidecar (Words Word)
open NC4.Sparse (Byte)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

def streamWords (data : ByteArray) : Option Words := do
  unless data.size == 351541 * 4 do none
  let mut out : Array Word := #[]
  for i in [:data.size / 4] do
    let j := i * 4
    out := out.push (BitVec.ofNat 32 (data[j]!.toNat + 256 * data[j+1]!.toNat +
      65536 * data[j+2]!.toNat + 16777216 * data[j+3]!.toNat))
  return out.toList

def source (w : Words) (role : String) : Option HashRead.Source :=
  let segment := fun i j => (w.drop i).take j
  let hdr := w.take 271
  match role with
  | "unified" => some (.lookup .unified_reduced_machine
      ⟨segment 271 2, segment 273 128, segment 401 128, segment 529 128⟩ hdr)
  | "blake" => some (.lookup .blake2_with_extended_control
      ⟨[], segment 186146 128, segment 186274 128, segment 186402 128⟩ hdr)
  | "memory" => some (.memory hdr 1
      ([128] ++ segment 271 2 ++ List.replicate 13 0 ++ segment 401 128) (segment 186274 128))
  | _ => none

private def u32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256 * b[i+1]!.toNat + 65536 * b[i+2]!.toNat + 16777216 * b[i+3]!.toNat

private def parseReader (data : ByteArray) : Option (List Entry × Entry) := do
  let mut pos := 0
  let mut es := #[]
  for i in [:68] do
    unless pos+80 ≤ data.size && u32 data pos == 0 do none
    let some r := FinalizeRead.decode ((data.extract (pos+4) (pos+80)).data.toList.map UInt8.toBitVec)
      | none
    pos := pos + 80
    if i == 67 then
      unless pos + 43 * 40 == data.size do none
      return (es.toList,⟨r,6,[]⟩)
    let mut first := 0
    let mut rest := #[]
    for _ in [:data.size / 44] do
      if pos+44 > data.size || u32 data pos != 1 then break
      let n := u32 data (pos+8)
      unless n > 0 && pos+44*n ≤ data.size do none
      if first == 0 then
        first := n
      else
        let base := pos+12
        let b : HashRead.Block := fun j => BitVec.ofNat 32 (u32 data (base + 4*j.val))
        rest := rest.push (⟨n,b⟩ : Extra)
      pos := pos + 44*n
    es := es.push (⟨r,first,rest.toList⟩ : Entry)
  none

def bytes (data : ByteArray) : List Byte := data.data.toList.map UInt8.toBitVec

def decode (data : ByteArray) : Option (List Entry × Entry) := do
  let p ← parseReader data
  if audit p.1 p.2 (bytes data) then some p else none

theorem decoded {data : ByteArray} {es : List Entry} {mem : Entry}
    (ok : decode data = some (es, mem)) : audit es mem (bytes data) = true := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq] at ok
  obtain ⟨_,_,h,rfl⟩ := ok
  exact h

theorem wire_exact {data : ByteArray} {es : List Entry} {mem : Entry}
    (ok : decode data = some (es, mem)) :
    es.length = 67 ∧ bytes data = wire es mem := by
  have h := accounted (decoded ok)
  exact ⟨h.1,h.2.2.2.2.1⟩

def location (w : Words) : String → Option (Nat × Nat)
  | "unified" => some (0,657)
  | "blake" => some (34,186530)
  | "memory" => some (67,w.length-66)
  | _ => none

def checkEntry (s : HashRead.Source) (w : Words) (n : UInt64) (e : Entry) :
    Option FinalizeRead.Sample := do
  let a ← VerifierReads.sample s n e.row
  if e.first = (if s.isMemory then 6 else 2) ∧
      (s.isMemory = true → externalWords (w.take 271) = a.reduced) then some a else none

theorem checked {s : HashRead.Source} {w : Words} {n : UInt64} {e : Entry}
    {a : FinalizeRead.Sample} (ok : checkEntry s w n e = some a) :
    VerifierReads.sample s n e.row = some a ∧
    e.first = (if s.isMemory then 6 else 2) ∧
    (s.isMemory = true → externalWords (w.take 271) = a.reduced) := by
  simp only [checkEntry,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq] at ok
  obtain ⟨_,draw,h,rfl⟩ := ok
  exact ⟨draw,h⟩

open NC4.Sparse (bytesOf)
open WorkStops.CPU.Bridge Worker.RecordedRun
open ProbePacket (Launch Packet)

variable {w : Words} {l : Launch} {es : List Entry} {e mem : Entry}
  {data : ByteArray} {n : UInt64} {a : FinalizeRead.Sample} {i : Nat}
  {J : Type} {c : Worker.Config J} {ns : List Nat} {ps : List Packet} {xs : List Input}
  {r : FinalizeRead.Row} {packets verify : List Byte}
  {padded reduced : Words} {last : HashRead.Block}

/-- Identify the exact occurrence, even if another reader entry has identical words. -/
theorem work_at (ok : decode data = some (es, mem)) (idx : i < 67)
    (entry : (es ++ [mem])[i]? = some e)
    (lookup : l.src.isMemory = false)
    (draw : checkEntry l.src w n e = some a) :
    (es.take i).length = i ∧
    bytes data = bytesOf ((es.take i).flatMap (fun x => x.words false) ++
      e.body false ++ e.rest.flatMap Extra.words ++
      (es.drop (i+1)).flatMap (fun x => x.words false) ++ mem.words true) ∧
    VerifierReads.capture l.src n e.row (bytesOf (e.body false)) = some a := by
  have lt : i < es.length := by rw [(wire_exact ok).1]; exact idx
  rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt] at entry
  have splitAt : es = es.take i ++ e :: es.drop (i+1) := by
    rw [← Option.some.inj entry,List.getElem_cons_drop lt,List.take_append_drop]
  have cap := observed (checked draw).2.1 (checked draw).1
  rw [lookup] at cap
  exact ⟨by rw [List.length_take,Nat.min_eq_left lt.le],
    located (decoded ok) _ _ _ splitAt,cap⟩

theorem memory_at (ok : decode data = some (es, mem))
    (entry : (es ++ [mem])[67]? = some e) (memory : l.src.isMemory = true)
    (draw : checkEntry l.src w n e = some a) :
    e = mem ∧ bytes data = bytesOf (es.flatMap (fun x => x.words false) ++
      (0 :: e.row.words ++ nextWords a.padded)) ∧ externalWords (w.take 271) = a.reduced := by
  have len := (wire_exact ok).1
  rw [List.getElem?_append_right len.le,len,Nat.sub_self] at entry
  have eq : mem = e := Option.some.inj entry
  subst e
  exact ⟨rfl,ReaderReplay.suffix (decoded ok) memory (checked draw).1,
    (checked draw).2.2 memory⟩

theorem agreement
    (done : finish c l ns ps packets xs n verify padded reduced last = some r)
    (draw : checkEntry l.src w n e = some a) :
    verify = e.row.bytes ∧ e.row = r ∧ a.padded = padded ∧
    a.reduced = reduced ∧ a.last = last ∧
    RepeatReads.replay l ns [ReaderReplay.call l e a n] e.row.bytes =
      some [ReaderReplay.visit l e a n] := by
  have got := (checked draw).1
  obtain ⟨eq,_,_,p,q,z⟩ := ReaderReplay.match_launch done got
  have v : verify = r.bytes := by
    have log := (RepeatReads.finished done).1
    unfold finish at done
    split at done
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.ite_none_right_eq_some,Option.some.injEq] at done
      obtain ⟨_,final,_,rfl⟩ := done
      exact ((FinalizeRead.finalize_iff log _ _ _).mp final).1
    contradiction
  exact ⟨by rw [eq]; exact v,eq,p,q,z,ReaderReplay.recheck done got⟩

#print axioms work_at
#print axioms memory_at
#print axioms agreement

#print axioms decoded
#print axioms wire_exact
#print axioms checked
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ArchiveReader
